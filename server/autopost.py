"""Автопостинг в Telegram-канал: свежая новость технологий → пост от ИИ → картинка → черновик владельцу
с кнопками → публикация только после «✅ Опубликовать».

Настройки (settings.txt):
    CHANNEL_ID=@my_channel            канал (бот-админка должен быть в нём админом с правом публикации)
    AUTOPOST_TIMES=10:00,14:00,19:00  когда готовить черновики (время сервера с учётом TZ_OFFSET)
    GEMINI_API_KEY=                   необязательно: ИИ-картинки через Gemini; без ключа — карточка
    GEMINI_IMAGE_MODEL=gemini-2.5-flash-image
"""
import asyncio
import base64
import html
import io
import json
import logging
import os
import re
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime

import httpx

log = logging.getLogger("autopost")
HERE = os.path.dirname(os.path.abspath(__file__))

FEEDS = [
    "https://techcrunch.com/feed/",
    "https://www.theverge.com/rss/index.xml",
    "https://www.engadget.com/rss.xml",
    "https://arstechnica.com/feed/",
    "https://www.newscientist.com/subject/technology/feed/",
    "https://habr.com/ru/rss/news/?fl=ru",
    "https://3dnews.ru/news/rss/",
    "https://www.ixbt.com/export/news.rss",
]

WRITER_SYSTEM = """Ты редактор популярного Telegram-канала о технологиях и ИИ для обычных людей (не программистов).
Тебе дают список свежих новостей (заголовок, краткое описание, ссылка). Выбери ОДНУ самую впечатляющую:
грандиозное достижение, рекорд, необычное изобретение, крупный запуск — то, что захочется переслать другу.
Не выбирай скучные корпоративные, финансовые, судебные и политические новости, слухи и обзоры гаджетов.

Напиши пост на русском:
- первая строка — цепляющий заголовок с одним эмодзи;
- 2–4 коротких абзаца: что произошло, почему это круто или важно, понятные сравнения;
- в конце — вопрос к подписчикам;
- ТОЛЬКО факты из описания новости: не придумывай цифры, имена и даты; если чего-то нет — не пиши;
- своими словами, без копирования фраз из источника; без хэштегов и без ссылок в тексте;
- длина текста 450–750 символов.

Верни ТОЛЬКО JSON без ```:
{"index": номер выбранной новости, "headline": "короткий заголовок для картинки, до 45 символов, без эмодзи",
 "text": "текст поста", "image_prompt": "English prompt for an illustration of this news: cinematic, vivid,
 no text, no logos, no real people's faces"}"""

REWRITE_HINT = "Напиши этот пост по-другому: другой заголовок, другой угол подачи, живее."


# ------------------------------------------------------------------ новости

def _text(el, *names):
    for n in names:
        x = el.find(n)
        if x is not None and (x.text or "").strip():
            return x.text.strip()
        for child in el:
            if child.tag.split("}")[-1] == n and (child.text or "").strip():
                return child.text.strip()
    return ""


def _clean(s: str, n: int = 400) -> str:
    s = re.sub(r"<[^>]+>", " ", html.unescape(s or ""))
    return re.sub(r"\s+", " ", s).strip()[:n]


def _date(s: str):
    if not s:
        return None
    try:
        d = parsedate_to_datetime(s)
    except Exception:
        try:
            d = datetime.fromisoformat(s.replace("Z", "+00:00"))
        except Exception:
            return None
    return d if d.tzinfo else d.replace(tzinfo=timezone.utc)


def parse_feed(data: bytes) -> list:
    items = []
    try:
        root = ET.fromstring(data)
    except ET.ParseError:
        return items
    for el in root.iter():
        tag = el.tag.split("}")[-1]
        if tag not in ("item", "entry"):
            continue
        link = _text(el, "link")
        if not link:
            for child in el:
                if child.tag.split("}")[-1] == "link" and child.get("href"):
                    if child.get("rel", "alternate") == "alternate":
                        link = child.get("href")
                        break
        title = _clean(_text(el, "title"), 200)
        summary = _clean(_text(el, "description", "summary", "content"), 500)
        date = _date(_text(el, "pubDate", "published", "updated", "date"))
        if title and link.startswith("http"):
            items.append({"title": title, "summary": summary, "link": link, "date": date})
    return items


async def fetch_news(seen: set, hours: int = 36) -> list:
    """Свежие новости за последние часы из всех лент, без уже использованных ссылок."""
    out, since = [], datetime.now(timezone.utc) - timedelta(hours=hours)
    async with httpx.AsyncClient(timeout=20, follow_redirects=True,
                                 headers={"User-Agent": "Mozilla/5.0 (BotFactory autopost)"}) as c:
        async def one(url):
            try:
                r = await c.get(url)
                return parse_feed(r.content) if r.status_code == 200 else []
            except Exception:
                return []
        for items in await asyncio.gather(*(one(u) for u in FEEDS)):
            for it in items[:25]:
                if it["link"] in seen or (it["date"] and it["date"] < since):
                    continue
                out.append(it)
    out.sort(key=lambda x: x["date"] or since, reverse=True)
    return out[:40]


# ------------------------------------------------------------------ текст

async def write_post(ai_request, news: list, extra: str = "") -> dict:
    lst = "\n".join(f"{i}. {n['title']} — {n['summary'][:300]} ({n['link']})" for i, n in enumerate(news))
    text = await ai_request(WRITER_SYSTEM, [{"role": "user", "content": (extra + "\n\n" if extra else "") + lst}],
                            max_tokens=1500, temperature=0.8)
    m = re.search(r"\{.*\}", text, re.S)
    if not m:
        raise ValueError("ИИ не вернул JSON")
    d = json.loads(m.group(0))
    i = int(d.get("index", 0))
    if not 0 <= i < len(news):
        i = 0
    return {"headline": str(d.get("headline") or news[i]["title"])[:60],
            "text": str(d.get("text") or "").strip()[:950],
            "image_prompt": str(d.get("image_prompt") or news[i]["title"])[:900],
            "link": news[i]["link"], "source_title": news[i]["title"]}


def caption(post: dict, channel: str = "") -> str:
    """Подпись к фото (лимит Telegram — 1024 символа)."""
    src = f'\n\n<a href="{html.escape(post["link"], quote=True)}">Источник</a>'
    tail = f" · {html.escape(channel)}" if channel.startswith("@") else ""
    body = html.escape(post["text"])
    room = 1024 - len(src) - len(tail) - 5
    if len(body) > room:
        body = body[:room].rsplit(" ", 1)[0] + "…"
    return body + src + tail


# ------------------------------------------------------------------ картинка

def _font(size: int):
    from PIL import ImageFont
    for fp in ("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
               "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
               "/System/Library/Fonts/Supplemental/Arial Bold.ttf",
               "/Library/Fonts/Arial Bold.ttf"):
        if os.path.exists(fp):
            return ImageFont.truetype(fp, size)
    return ImageFont.load_default()


def card_png(headline: str, channel: str = "") -> bytes:
    """Бесплатная картинка: заголовок на фирменном градиенте канала (1080×1080)."""
    from PIL import Image, ImageDraw, ImageFilter
    W = 1080
    img = Image.new("RGB", (W, W))
    px = img.load()
    a, b = (76, 29, 149), (8, 145, 178)
    for y in range(W):
        for x in range(0, W, 2):
            t = (x * 0.6 + y) / (W * 1.6)
            c = tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))
            px[x, y] = c
            px[min(x + 1, W - 1), y] = c
    glow = Image.new("RGBA", (W, W), (0, 0, 0, 0))
    g = ImageDraw.Draw(glow)
    g.ellipse((640, -180, 1240, 420), fill=(244, 114, 182, 120))
    g.ellipse((-260, 620, 420, 1300), fill=(34, 211, 238, 110))
    glow = glow.filter(ImageFilter.GaussianBlur(90))
    ImageDraw.Draw(glow).rounded_rectangle((80, 90, 410, 150), radius=30, fill=(255, 255, 255, 46))  # бейдж
    img = Image.alpha_composite(img.convert("RGBA"), glow)
    d = ImageDraw.Draw(img)
    d.text((112, 103), "ТЕХНОЛОГИИ", font=_font(32), fill="white")
    # заголовок с переносом строк
    words, lines, size = headline.upper().split(), [], 92
    while size > 48:
        font, lines, cur = _font(size), [], ""
        for w in words:
            test = (cur + " " + w).strip()
            if d.textlength(test, font=font) <= W - 160:
                cur = test
            else:
                lines.append(cur)
                cur = w
        lines.append(cur)
        if len(lines) <= 5:
            break
        size -= 8
    y = (W - len(lines) * int(size * 1.15)) // 2 + 30
    for ln in lines:
        d.text((80, y), ln, font=font, fill="white")
        y += int(size * 1.15)
    d.rounded_rectangle((80, y + 20, 280, y + 32), radius=6, fill=(34, 211, 238))
    if channel:
        d.text((80, W - 120), channel, font=_font(36), fill=(255, 255, 255, 220))
    buf = io.BytesIO()
    img.convert("RGB").save(buf, "PNG")
    return buf.getvalue()


async def gemini_png(prompt: str, key: str, model: str) -> bytes:
    """ИИ-картинка через Gemini API. Возвращает PNG/JPEG или бросает исключение."""
    url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent"
    body = {"contents": [{"parts": [{"text": prompt + ". Square 1:1 composition. No text, no logos."}]}],
            "generationConfig": {"responseModalities": ["IMAGE"]}}
    async with httpx.AsyncClient(timeout=120) as c:
        r = await c.post(url, params={"key": key}, json=body)
    if r.status_code != 200:
        raise RuntimeError(f"Gemini {r.status_code}: {r.text[:200]}")
    for cand in r.json().get("candidates", []):
        for part in cand.get("content", {}).get("parts", []):
            data = (part.get("inlineData") or part.get("inline_data") or {}).get("data")
            if data:
                return base64.b64decode(data)
    raise RuntimeError("Gemini не вернул картинку")


async def make_image(post: dict, channel: str, key: str = "", model: str = "") -> bytes:
    if key:
        try:
            return await gemini_png(post["image_prompt"], key, model or "gemini-2.5-flash-image")
        except Exception as e:
            log.warning("gemini image failed, using card: %s", e)
    return await asyncio.to_thread(card_png, post["headline"], channel)
