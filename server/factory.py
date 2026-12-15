"""
Бот-фабрика: владелец бизнеса описывает своими словами, какой бот ему нужен,
вставляет токен нового бота из @BotFather, а ИИ собирает и настраивает бота
из готовых надёжных блоков:

  booking  - запись клиентов на услуги (дни, свободное время, напоминания)
  catalog  - каталог товаров, корзина и заказы
  faq      - ответы на частые вопросы
  contacts - адрес, телефон, часы работы

ИИ не пишет программный код, он только заполняет настройки (JSON).
Все боты работают внутри одной программы.
"""

import asyncio
import hashlib
import hmac
import html
import json
import logging
import os
import random
import secrets
import re
import shutil
import sqlite3
import subprocess
import tempfile
import zipfile
from io import BytesIO
from urllib.parse import parse_qsl, quote
from datetime import date, datetime, timedelta, timezone

import httpx

try:  # корневые сертификаты для HTTPS (на Mac у некоторых сборок Python их нет)
    import certifi
    os.environ.setdefault("SSL_CERT_FILE", certifi.where())
except ImportError:
    pass
from aiogram import BaseMiddleware, Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.exceptions import TelegramAPIError
from aiogram.filters import Command, CommandStart
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (
    CallbackQuery,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    KeyboardButton,
    Message,
    ReplyKeyboardMarkup,
    WebAppInfo,
    MenuButtonWebApp,
    MenuButtonDefault,
    BufferedInputFile,
    LabeledPrice,
    PreCheckoutQuery,
    FSInputFile,
)
from aiogram.utils.token import TokenValidationError, validate_token

log = logging.getLogger("factory")


# --------------------------------------------------------------- settings

def load_env(path: str = ".env") -> None:
    """Читает .env рядом с программой (ключ=значение), если он есть."""
    if not os.path.exists(path):
        return
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


load_env()
load_env("settings.txt")
FACTORY_TOKEN = os.getenv("FACTORY_TOKEN", "")
AI_PROVIDER = os.getenv("AI_PROVIDER", "anthropic").lower()      # anthropic | openai
AI_API_KEY = os.getenv("AI_API_KEY", "")
AI_MODEL = os.getenv("AI_MODEL", "claude-haiku-5-5")
AI_BASE_URL = os.getenv("AI_BASE_URL", "https://api.openai.com/v1")  # для AI_PROVIDER=openai
TZ_OFFSET = int(os.getenv("TZ_OFFSET", "3"))                     # часовой пояс бизнеса, часы от UTC
MAX_BOTS_PER_USER = int(os.getenv("MAX_BOTS_PER_USER", "3"))
FACTORY_WEBAPP_URL = os.getenv("FACTORY_WEBAPP_URL", "").strip()  # https-ссылка на мини-приложение фабрики
VOICE = os.getenv("VOICE", "1") != "0"                       # голосовые сообщения в ИИ-чатах
AI_DAILY_LIMIT = int(os.getenv("AI_DAILY_LIMIT", "30"))      # вопросов к ИИ от одного клиента в день
DB_PATH = os.getenv("DB_PATH", "factory.db")
PRICE_STARS = int(os.getenv("PRICE_STARS", "500") or 0)      # цена подписки на 30 дней в звёздах; 0 — бесплатно
TRIAL_DAYS = int(os.getenv("TRIAL_DAYS", "30") or 0)         # бесплатный период для нового бота
ADMIN_ID = int(os.getenv("ADMIN_ID", "0") or 0)              # ваш Telegram ID: статистика, оплаты, бесплатные боты
BACKUP_DAYS = int(os.getenv("BACKUP_DAYS", "14") or 0)       # сколько дней хранить копии базы
SUB_PERIOD = 30 * 24 * 3600
FREE_TRIAL_BOTS = int(os.getenv("FREE_TRIAL_BOTS", "2") or 0)  # сколько ботов у одного владельца получают бесплатный месяц
PUBLIC_URL = os.getenv("PUBLIC_URL", "").strip().rstrip("/")  # https-адрес сервера фабрики: тогда мини-приложения публикуются сами
WEB_PORT = int(os.getenv("WEB_PORT", "8080") or 8080)
APK_PRICE_STARS = int(os.getenv("APK_PRICE_STARS", "500") or 0)  # цена одного Android-приложения (APK) в звёздах
PWA_PRICE_STARS = int(os.getenv("PWA_PRICE_STARS", "500") or 0)  # цена приложения-ссылки для iPhone в звёздах
FREE_EDITS = int(os.getenv("FREE_EDITS", "2") or 0)              # бесплатных доработок словами после покупки
ADMIN_BOT_TOKEN = os.getenv("ADMIN_BOT_TOKEN", "").strip()        # отдельный бот-админка: уведомления и статистика
CHANNEL_ID = os.getenv("CHANNEL_ID", "").strip()                  # канал для автопостинга, например @my_channel
AUTOPOST_TIMES = [t.strip() for t in os.getenv("AUTOPOST_TIMES", "10:00,14:00,19:00").split(",")
                  if re.fullmatch(r"\d{2}:\d{2}", t.strip())]
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "").strip()          # необязательно: ИИ-картинки для постов
GEMINI_IMAGE_MODEL = os.getenv("GEMINI_IMAGE_MODEL", "gemini-2.5-flash-image").strip()                                   # Telegram разрешает подписки только на 30 дней

DAYS = ["mon", "tue", "wed", "thu", "fri", "sat", "sun"]
RU_DAYS = ["Пн", "Вт", "Ср", "Чт", "Пт", "Сб", "Вс"]
MODULES = ["booking", "catalog", "faq", "contacts"]


def esc(s) -> str:
    return html.escape(str(s or ""))


def local_now() -> datetime:
    return datetime.now(timezone.utc).replace(tzinfo=None) + timedelta(hours=TZ_OFFSET)


# --------------------------------------------------------------- database

class DB:
    def __init__(self, path: str):
        self.c = sqlite3.connect(path)
        self.c.row_factory = sqlite3.Row
        self.c.executescript(
            """
            CREATE TABLE IF NOT EXISTS bots(
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                owner_id INTEGER NOT NULL,
                token TEXT UNIQUE NOT NULL,
                username TEXT,
                config TEXT NOT NULL,
                active INTEGER DEFAULT 1,
                created TEXT);
            CREATE TABLE IF NOT EXISTS users(
                bot_id INTEGER, user_id INTEGER,
                PRIMARY KEY(bot_id, user_id));
            CREATE TABLE IF NOT EXISTS bookings(
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                bot_id INTEGER, client_id INTEGER, client_name TEXT, phone TEXT,
                service TEXT, start TEXT, duration_min INTEGER,
                status TEXT DEFAULT 'active', r24 INTEGER DEFAULT 0, r2 INTEGER DEFAULT 0);
            CREATE TABLE IF NOT EXISTS orders(
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                bot_id INTEGER, client_id INTEGER, client_name TEXT, phone TEXT,
                address TEXT, items TEXT, total INTEGER, created TEXT,
                status TEXT DEFAULT 'new');
            CREATE TABLE IF NOT EXISTS payments(
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                bot_id INTEGER, owner_id INTEGER, stars INTEGER, charge_id TEXT,
                recurring INTEGER DEFAULT 0, paid_until TEXT, created TEXT);
            CREATE TABLE IF NOT EXISTS trials(owner_id INTEGER PRIMARY KEY, used INTEGER DEFAULT 0);
            CREATE TABLE IF NOT EXISTS kv(k TEXT PRIMARY KEY, v TEXT);
            CREATE TABLE IF NOT EXISTS ap_seen(link TEXT PRIMARY KEY, created TEXT);
            CREATE TABLE IF NOT EXISTS ap_drafts(
                id INTEGER PRIMARY KEY AUTOINCREMENT, link TEXT, source_title TEXT, headline TEXT, text TEXT,
                image_prompt TEXT, status TEXT DEFAULT 'new', created TEXT);
            CREATE TABLE IF NOT EXISTS fusers(
                user_id INTEGER PRIMARY KEY, name TEXT, username TEXT, lang TEXT, premium INTEGER DEFAULT 0,
                first_seen TEXT, last_seen TEXT, platform TEXT, platform_day TEXT);
            CREATE TABLE IF NOT EXISTS apk_orders(
                id INTEGER PRIMARY KEY AUTOINCREMENT, owner_id INTEGER, description TEXT,
                status TEXT DEFAULT 'new', charge_id TEXT, stars INTEGER DEFAULT 0, created TEXT);
            CREATE TABLE IF NOT EXISTS webapps(
                slug TEXT PRIMARY KEY, bot_id INTEGER, html TEXT, description TEXT, updated TEXT);
            """
        )
        cols = {r["name"] for r in self.c.execute("PRAGMA table_info(bots)").fetchall()}
        for col, ddl in (("paid_until", "TEXT"), ("suspended", "INTEGER DEFAULT 0"), ("warned", "INTEGER DEFAULT 0")):
            if col not in cols:
                self.c.execute(f"ALTER TABLE bots ADD COLUMN {col} {ddl}")
        ocols = {r["name"] for r in self.c.execute("PRAGMA table_info(apk_orders)").fetchall()}
        for col, ddl in (("kind", "TEXT DEFAULT 'apk'"), ("html", "TEXT"), ("name", "TEXT"), ("pkg", "TEXT"),
                         ("slug", "TEXT"), ("edits", "INTEGER DEFAULT 0"), ("source_id", "INTEGER")):
            if col not in ocols:
                self.c.execute(f"ALTER TABLE apk_orders ADD COLUMN {col} {ddl}")
        # бесплатный месяц уже использованных ботов засчитываем владельцам
        self.c.execute("INSERT OR IGNORE INTO trials(owner_id, used) SELECT owner_id, COUNT(*) FROM bots GROUP BY owner_id")
        # ботам, созданным до появления оплаты, даём полный бесплатный период с сегодняшнего дня
        self.c.execute("UPDATE bots SET paid_until=? WHERE paid_until IS NULL",
                       ((local_now() + timedelta(days=TRIAL_DAYS)).isoformat(sep=" ")[:16],))
        self.c.commit()

    def q(self, sql, *a):
        return self.c.execute(sql, a).fetchall()

    def x(self, sql, *a):
        cur = self.c.execute(sql, a)
        self.c.commit()
        return cur.lastrowid

    # bots
    def bots_of(self, owner_id):
        return self.q("SELECT * FROM bots WHERE owner_id=? ORDER BY id", owner_id)

    def bot(self, bot_id):
        r = self.q("SELECT * FROM bots WHERE id=?", bot_id)
        return r[0] if r else None

    def active_bots(self):
        return self.q("SELECT * FROM bots WHERE active=1")

    # bookings
    def bookings_on(self, bot_id, day: date):
        return self.q(
            "SELECT * FROM bookings WHERE bot_id=? AND status='active' AND start LIKE ?",
            bot_id, day.isoformat() + "%")


DBI: DB = None  # type: ignore


# --------------------------------------------------------------- AI

AI_SYSTEM = """Ты настраиваешь Telegram-бота для малого бизнеса. Бот собирается из готовых блоков:
- "booking": запись клиентов на услуги по расписанию (салоны, барбершопы, мастера, репетиторы, автосервисы, студии);
- "catalog": каталог товаров с корзиной и заказами (кафе с доставкой, магазины, кондитерские, цветы);
- "faq": ответы на частые вопросы;
- "contacts": адрес, телефон, часы работы.

По описанию владельца верни ТОЛЬКО JSON, без пояснений и без ```, строго такого вида:
{
 "business_name": "Название",
 "welcome": "Приветствие клиенту, 1-2 предложения",
 "address": "",
 "phone": "",
 "modules": ["booking", "faq", "contacts"],
 "services": [{"name": "Стрижка", "price": 1500, "duration_min": 60}],
 "schedule": {"mon": ["10:00", "20:00"], "tue": ["10:00", "20:00"], "wed": ["10:00", "20:00"],
              "thu": ["10:00", "20:00"], "fri": ["10:00", "20:00"], "sat": ["11:00", "18:00"], "sun": null},
 "slot_step_min": 30,
 "catalog": [{"name": "Пицца Маргарита", "price": 590, "description": "30 см"}],
 "order_note": "Как получить заказ: доставка, самовывоз, оплата",
 "faq": [{"q": "Вопрос", "a": "Ответ"}],
 "ai_chat": true
}

Правила:
- Выбери в "modules" только нужные блоки. "faq" и "contacts" нужны почти всегда.
- "services" и "schedule" заполняй, если есть "booking"; "catalog" и "order_note", если есть "catalog". Иначе оставь пустые [] и "".
- Все тексты на русском, вежливые и короткие.
- Чего нет в описании, придумай разумно для такого бизнеса. Но адрес и телефон не выдумывай: если их нет, оставь "".
- Цены целыми рублями. duration_min кратно 15. Выходной день: null. Время в формате "ЧЧ:ММ".
- "ai_chat" (ИИ-консультант для клиентов) по умолчанию true; false, только если владелец просит его выключить.
- 3-6 частых вопросов. Не больше 15 услуг и 30 товаров.
- Если просят бота для мошенничества, спама, азартных игр, продажи запрещённого или что-то незаконное,
  верни {"error": "коротко, почему нельзя"}."""


class AIError(Exception):
    pass


async def ai_request(system: str, messages: list, max_tokens: int = 3000, temperature: float = 0.3) -> str:
    """Один запрос к ИИ. messages: [{"role": "user"|"assistant", "content": "..."}]."""
    if not AI_API_KEY:
        raise AIError("не задан AI_API_KEY в настройках фабрики")
    async with httpx.AsyncClient(timeout=httpx.Timeout(240, connect=20)) as c:
        if AI_PROVIDER == "openai":
            r = await c.post(
                AI_BASE_URL.rstrip("/") + "/chat/completions",
                headers={"Authorization": f"Bearer {AI_API_KEY}"},
                json={"model": AI_MODEL, "temperature": temperature, "max_tokens": max_tokens,
                      "messages": [{"role": "system", "content": system}] + messages})
            if r.status_code != 200:
                raise AIError(f"ИИ ответил ошибкой {r.status_code}: {r.text[:200]}")
            return r.json()["choices"][0]["message"]["content"]
        r = await c.post(
            "https://api.anthropic.com/v1/messages",
            headers={"x-api-key": AI_API_KEY, "anthropic-version": "2023-06-01"},
            json={"model": AI_MODEL, "max_tokens": max_tokens, "system": system, "messages": messages,
                  "temperature": temperature})
        if r.status_code != 200:
            raise AIError(f"ИИ ответил ошибкой {r.status_code}: {r.text[:200]}")
        return "".join(b.get("text", "") for b in r.json().get("content", []) if b.get("type") == "text")


async def ai_call(prompt: str) -> str:
    return await ai_request(AI_SYSTEM, [{"role": "user", "content": prompt}])


def consultant_system(cfg: dict) -> str:
    info = {k: cfg[k] for k in ("business_name", "address", "phone", "services", "schedule", "catalog",
                                "order_note", "faq") if cfg.get(k)}
    if "booking" not in cfg["modules"]:
        info.pop("schedule", None)
        info.pop("services", None)
    btns = []
    if "booking" in cfg["modules"]:
        btns.append("«📅 Записаться»")
    if "catalog" in cfg["modules"]:
        btns.append("«🛍 Каталог»")
    return ("Ты — вежливый администратор бизнеса в Telegram-боте, отвечаешь клиентам.\n"
            "Сведения о бизнесе (JSON):\n" + json.dumps(info, ensure_ascii=False) + "\n\n"
            "Правила:\n- Отвечай по-русски, коротко и дружелюбно, 1–4 предложения, без markdown.\n"
            "- Цены, услуги, товары, адрес и часы работы бери только из сведений выше. Если чего-то там нет, "
            "честно скажи, что не знаешь, и предложи позвонить" + (" по телефону " + cfg["phone"] if cfg.get("phone") else "") + ".\n"
            "- Не обещай скидок и того, чего нет в сведениях.\n"
            + ("- Если клиент хочет записаться или заказать, подскажи нажать кнопку " + " или ".join(btns) + " в меню.\n" if btns else "")
            + "- На посторонние вопросы можно ответить кратко, но мягко возвращай разговор к бизнесу.\n"
            "- Не помогай с опасным, незаконным или неприличным.")


def parse_json(text: str) -> dict:
    m = re.search(r"\{.*\}", text, re.S)
    if not m:
        raise AIError("ИИ вернул не настройки, а текст. Попробуйте описать иначе.")
    try:
        return json.loads(m.group(0))
    except json.JSONDecodeError as e:
        raise AIError(f"ИИ вернул испорченные настройки ({e.msg}). Попробуйте ещё раз.")


def _time_ok(s) -> bool:
    return isinstance(s, str) and re.fullmatch(r"([01]\d|2[0-3]):[0-5]\d", s) is not None


def _int(v, default=0, lo=0, hi=10_000_000):
    try:
        return max(lo, min(hi, int(round(float(v)))))
    except (TypeError, ValueError):
        return default


def normalize(cfg: dict) -> dict:
    """Приводит ответ ИИ к безопасному виду: типы, пределы, значения по умолчанию."""
    if not isinstance(cfg, dict):
        raise AIError("ИИ вернул настройки в неверном формате")
    if cfg.get("error"):
        raise AIError(str(cfg["error"])[:300])
    out = {
        "business_name": str(cfg.get("business_name") or "Наш бизнес")[:80],
        "welcome": str(cfg.get("welcome") or "Здравствуйте! Чем можем помочь?")[:600],
        "address": str(cfg.get("address") or "")[:200],
        "phone": str(cfg.get("phone") or "")[:40],
        "order_note": str(cfg.get("order_note") or "")[:500],
    }
    mods = [m for m in (cfg.get("modules") or []) if m in MODULES]
    out["modules"] = mods or ["faq", "contacts"]
    out["ai_chat"] = cfg.get("ai_chat", True) is not False

    services = []
    for s in (cfg.get("services") or [])[:15]:
        if isinstance(s, dict) and s.get("name"):
            dur = _int(s.get("duration_min"), 60, 15, 600)
            dur = max(15, int(round(dur / 15.0)) * 15)
            services.append({"name": str(s["name"])[:60], "price": _int(s.get("price")), "duration_min": dur})
    out["services"] = services

    sched = {}
    src = cfg.get("schedule") or {}
    for d in DAYS:
        v = src.get(d) if isinstance(src, dict) else None
        if isinstance(v, list) and len(v) == 2 and _time_ok(v[0]) and _time_ok(v[1]) and v[0] < v[1]:
            sched[d] = [v[0], v[1]]
        else:
            sched[d] = None
    if all(v is None for v in sched.values()) and "booking" in out["modules"]:
        sched = {d: (["10:00", "20:00"] if i < 6 else None) for i, d in enumerate(DAYS)}
    out["schedule"] = sched
    step = _int(cfg.get("slot_step_min"), 30)
    out["slot_step_min"] = step if step in (15, 30, 60) else 30

    catalog = []
    for it in (cfg.get("catalog") or [])[:30]:
        if isinstance(it, dict) and it.get("name"):
            catalog.append({"name": str(it["name"])[:60], "price": _int(it.get("price")),
                            "description": str(it.get("description") or "")[:200]})
    out["catalog"] = catalog

    faq = []
    for f in (cfg.get("faq") or [])[:10]:
        if isinstance(f, dict) and f.get("q") and f.get("a"):
            faq.append({"q": str(f["q"])[:100], "a": str(f["a"])[:800]})
    out["faq"] = faq

    # блок без содержимого не включаем
    if not out["services"] and "booking" in out["modules"]:
        out["modules"].remove("booking")
    if not out["catalog"] and "catalog" in out["modules"]:
        out["modules"].remove("catalog")
    if not out["faq"] and "faq" in out["modules"]:
        out["modules"].remove("faq")
    if "contacts" not in out["modules"]:
        out["modules"].append("contacts")
    return out


async def ai_create(description: str) -> dict:
    return normalize(parse_json(await ai_call("Описание бизнеса от владельца:\n" + description)))


async def ai_edit(cfg: dict, change: str) -> dict:
    prompt = ("Текущие настройки бота:\n" + json.dumps(cfg, ensure_ascii=False) +
              "\n\nВладелец просит изменить:\n" + change +
              "\n\nВерни полный обновлённый JSON со всеми полями.")
    return normalize(parse_json(await ai_call(prompt)))


def summary(cfg: dict) -> str:
    names = {"booking": "запись клиентов", "catalog": "каталог и заказы", "faq": "частые вопросы", "contacts": "контакты"}
    lines = [f"<b>{esc(cfg['business_name'])}</b>",
             "Блоки: " + ", ".join(names[m] for m in cfg["modules"]), "",
             f"Приветствие: {esc(cfg['welcome'])}"]
    if "booking" in cfg["modules"]:
        lines += ["", "<b>Услуги:</b>"]
        lines += [f"• {esc(s['name'])} — {s['price']} ₽, {s['duration_min']} мин" for s in cfg["services"]]
        lines += ["", "<b>Расписание:</b>"]
        for i, d in enumerate(DAYS):
            v = cfg["schedule"][d]
            lines.append(f"{RU_DAYS[i]}: {v[0]}–{v[1]}" if v else f"{RU_DAYS[i]}: выходной")
    if "catalog" in cfg["modules"]:
        lines += ["", "<b>Каталог:</b>"]
        lines += [f"• {esc(c['name'])} — {c['price']} ₽" for c in cfg["catalog"]]
        if cfg["order_note"]:
            lines.append(esc(cfg["order_note"]))
    if "faq" in cfg["modules"]:
        lines += ["", f"<b>Частых вопросов:</b> {len(cfg['faq'])}"]
    lines += ["", "ИИ-консультант: " + ("включён" if cfg.get("ai_chat", True) else "выключен")]
    lines += ["", f"Адрес: {esc(cfg['address']) or 'не указан'}", f"Телефон: {esc(cfg['phone']) or 'не указан'}"]
    return "\n".join(lines)


# --------------------------------------------------------------- booking logic

def hm(s: str) -> int:
    h, m = s.split(":")
    return int(h) * 60 + int(m)


def free_slots(cfg: dict, existing, day: date, duration: int, now: datetime) -> list:
    """Свободные времена начала для услуги длительностью duration минут в этот день.
    existing: список (начало datetime, длительность в минутах) уже занятых записей."""
    hours = cfg["schedule"].get(DAYS[day.weekday()])
    if not hours:
        return []
    open_m, close_m = hm(hours[0]), hm(hours[1])
    step = cfg["slot_step_min"]
    busy = [(b.hour * 60 + b.minute, b.hour * 60 + b.minute + d) for b, d in existing]
    out = []
    t = open_m
    while t + duration <= close_m:
        start = datetime.combine(day, datetime.min.time()) + timedelta(minutes=t)
        if start >= now + timedelta(minutes=30) and all(t + duration <= a or t >= b for a, b in busy):
            out.append(f"{t // 60:02d}:{t % 60:02d}")
        t += step
    return out


def existing_on(bot_id: int, day: date):
    return [(datetime.fromisoformat(r["start"]), r["duration_min"]) for r in DBI.bookings_on(bot_id, day)]



# --------------------------------------------------------------- voice (голос)
# Распознавание речи: Vosk (github.com/alphacep/vosk-api), модель скачивается сама при первом голосовом.
# Голос ответа: на Mac — встроенный синтезатор (say), на сервере Linux — edge-tts.

VOSK_MODEL_URL = "https://alphacephei.com/vosk/models/vosk-model-small-ru-0.22.zip"
VOSK_DIR = os.path.join("models", "vosk-model-small-ru-0.22")
_vosk_model = None
_ru_voice = None


def _ffmpeg() -> str:
    exe = shutil.which("ffmpeg")
    if exe:
        return exe
    import imageio_ffmpeg  # ставится вместе с библиотеками фабрики, внутри есть ffmpeg
    return imageio_ffmpeg.get_ffmpeg_exe()


def _load_vosk():
    global _vosk_model
    if _vosk_model is None:
        import vosk
        vosk.SetLogLevel(-1)
        if not os.path.isdir(VOSK_DIR):
            log.info("скачиваю модель распознавания речи (около 45 МБ)...")
            os.makedirs("models", exist_ok=True)
            with httpx.Client(timeout=300, follow_redirects=True) as c:
                data = c.get(VOSK_MODEL_URL).content
            with zipfile.ZipFile(BytesIO(data)) as z:
                z.extractall("models")
        _vosk_model = vosk.Model(VOSK_DIR)
    return _vosk_model


def _stt_sync(ogg: bytes) -> str:
    import vosk
    pcm = subprocess.run([_ffmpeg(), "-loglevel", "error", "-i", "pipe:0", "-ar", "16000", "-ac", "1",
                          "-f", "s16le", "pipe:1"], input=ogg, capture_output=True, timeout=60).stdout
    rec = vosk.KaldiRecognizer(_load_vosk(), 16000)
    for i in range(0, len(pcm), 8000):
        rec.AcceptWaveform(pcm[i:i + 8000])
    return (json.loads(rec.FinalResult()).get("text") or "").strip()


def _ru_voice_name():
    global _ru_voice
    if _ru_voice is None:
        _ru_voice = ""
        try:
            out = subprocess.run(["say", "-v", "?"], capture_output=True, text=True, timeout=10).stdout
            names = [ln.split("  ")[0].strip() for ln in out.splitlines() if "ru_RU" in ln]
            _ru_voice = next((n for n in names if n.startswith("Milena")), names[0] if names else "")
        except Exception:
            pass
    return _ru_voice


EDGE_VOICE = os.getenv("EDGE_VOICE", "ru-RU-SvetlanaNeural")


def _edge_tts_sync(text: str):
    """Голос на сервере (Linux): edge-tts (github.com/rany2/edge-tts), бесплатно, нужен интернет. Отдаёт mp3."""
    try:
        import edge_tts
    except ImportError:
        return None

    async def run():
        buf = bytearray()
        async for ch in edge_tts.Communicate(text[:1500], EDGE_VOICE).stream():
            if ch.get("type") == "audio":
                buf += ch["data"]
        return bytes(buf)

    data = asyncio.run(run())
    return data or None


def _tts_sync(text: str):
    if not shutil.which("say") or not _ru_voice_name():
        return _edge_tts_sync(text)
    with tempfile.TemporaryDirectory() as d:
        src, out = os.path.join(d, "t.txt"), os.path.join(d, "v.m4a")
        with open(src, "w", encoding="utf-8") as f:
            f.write(text[:1500])
        subprocess.run(["say", "-v", _ru_voice_name(), "-f", src, "-o", out, "--file-format=m4af",
                        "--data-format=aac"], capture_output=True, timeout=120)
        if os.path.exists(out) and os.path.getsize(out) > 0:
            with open(out, "rb") as f:
                return f.read()
    return None


async def voice_to_text(m: Message) -> str:
    """Скачивает голосовое из Telegram и распознаёт речь. Пустая строка — не разобрал."""
    buf = BytesIO()
    await m.bot.download(m.voice, destination=buf)
    return await asyncio.to_thread(_stt_sync, buf.getvalue())


async def send_voice_reply(m: Message, text: str):
    try:
        audio = await asyncio.to_thread(_tts_sync, text)
    except Exception as e:
        log.warning("tts: %s", e)
        audio = None
    if audio:
        name = "answer.m4a" if shutil.which("say") else "answer.mp3"
        await m.answer_voice(BufferedInputFile(audio, filename=name))


async def heard(m: Message):
    """Текст голосового сообщения или None (и сообщение человеку), если не вышло."""
    try:
        await m.bot.send_chat_action(m.chat.id, "typing")
        text = await voice_to_text(m)
    except Exception as e:
        log.warning("stt: %s", e)
        await m.answer("Не получилось разобрать голосовое, напишите текстом, пожалуйста.")
        return None
    if not text:
        await m.answer("Не расслышал 🙈 Скажите ещё раз или напишите текстом.")
        return None
    await m.answer(f"🎙 <i>{esc(text)}</i>")
    return text

# --------------------------------------------------------------- child bots

class Book(StatesGroup):
    service = State()
    day = State()
    time = State()
    name = State()
    phone = State()


class Order(StatesGroup):
    name = State()
    phone = State()
    address = State()


class Owner(StatesGroup):
    broadcast = State()


class AskAI(StatesGroup):
    chat = State()


BTN_BOOK = "📅 Записаться"
BTN_MINE = "🗓 Мои записи"
BTN_PRICES = "💰 Услуги и цены"
BTN_CATALOG = "🛍 Каталог"
BTN_CART = "🧺 Корзина"
BTN_FAQ = "❓ Вопросы"
BTN_CONTACTS = "📍 Контакты"
BTN_AI = "🤖 Спросить ИИ"


def menu_for(cfg: dict) -> ReplyKeyboardMarkup:
    rows = []
    m = cfg["modules"]
    if "booking" in m:
        rows.append([KeyboardButton(text=BTN_BOOK)])
        rows.append([KeyboardButton(text=BTN_PRICES), KeyboardButton(text=BTN_MINE)])
    if "catalog" in m:
        rows.append([KeyboardButton(text=BTN_CATALOG), KeyboardButton(text=BTN_CART)])
    last = []
    if "faq" in m:
        last.append(KeyboardButton(text=BTN_FAQ))
    last.append(KeyboardButton(text=BTN_CONTACTS))
    rows.append(last)
    if AI_API_KEY and cfg.get("ai_chat", True):
        rows.append([KeyboardButton(text=BTN_AI)])
    return ReplyKeyboardMarkup(keyboard=rows, resize_keyboard=True)


def ikb(rows) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text=t, callback_data=d) for t, d in row] for row in rows])



async def poll_forever(dp: Dispatcher, bot: Bot, name: str, **kw):
    """Держит бота в сети: если связи с Telegram нет, пробует снова каждые 15 секунд."""
    while True:
        try:
            await dp.start_polling(bot, handle_signals=False, **kw)
            return  # остановлен вручную
        except asyncio.CancelledError:
            raise
        except Exception as e:
            log.warning("%s: нет связи с Telegram (%s), повтор через 15 с", name, type(e).__name__)
            await asyncio.sleep(15)


class ChildBot:
    def __init__(self, row):
        self.id = row["id"]
        self.owner_id = row["owner_id"]
        self.token = row["token"]
        self.username = row["username"]
        self.cfg = json.loads(row["config"])
        self.bot = None
        self.dp = None
        self.task = None
        self.carts = {}  # user_id -> {index: qty}
        self.ai_hist = {}  # user_id -> последние сообщения разговора с ИИ
        self.ai_used = {}  # (user_id, дата) -> сколько вопросов задано

    async def start(self):
        self.bot = Bot(self.token, default=DefaultBotProperties(parse_mode="HTML"))
        self.dp = Dispatcher(storage=MemoryStorage())
        self.dp.include_router(suspend_router(self))
        self.dp.include_router(hobby_router(self) if is_hobby(self.cfg) else child_router(self))
        self.task = asyncio.create_task(poll_forever(self.dp, self.bot, f"@{self.username}"))
        log.info("bot @%s started", self.username)

    async def stop(self):
        try:
            await self.dp.stop_polling()
        except Exception:
            if self.task:
                self.task.cancel()
        try:
            await self.bot.session.close()
        except Exception:
            pass

    async def notify_owner(self, text: str):
        """Уведомления владельцу приходят через бот-фабрику (владелец её уже запускал)."""
        try:
            await FACTORY_BOT.send_message(self.owner_id, f"<b>@{esc(self.username)}</b>\n{text}")
        except TelegramAPIError as e:
            log.warning("notify owner failed: %s", e)


RUNNING: dict = {}
FACTORY_BOT: Bot = None  # type: ignore


# --------------------------------------------------------------- оплата (Telegram Stars)

def billing_on() -> bool:
    return PRICE_STARS > 0


def paid_until(row) -> datetime:
    try:
        return datetime.fromisoformat(row["paid_until"])
    except Exception:
        return local_now() + timedelta(days=TRIAL_DAYS)


def is_free_owner(owner_id: int) -> bool:
    return bool(ADMIN_ID) and owner_id == ADMIN_ID


def is_suspended(bot_id: int) -> bool:
    if not billing_on():
        return False
    row = DBI.bot(bot_id)
    return bool(row and row["suspended"] and not is_free_owner(row["owner_id"]))


def sub_status(row) -> str:
    if not billing_on() or is_free_owner(row["owner_id"]):
        return "♾ бесплатно"
    until = paid_until(row)
    if row["suspended"] or until <= local_now():
        return "⛔️ приостановлен — нужна оплата"
    paid = DBI.q("SELECT 1 FROM payments WHERE bot_id=? LIMIT 1", row["id"])
    kind = "оплачен" if paid else "бесплатный период"
    return f"✅ {kind} до {until:%d.%m.%Y}"


async def invoice_link(row) -> str:
    return await FACTORY_BOT.create_invoice_link(
        title=f"Подписка на бота @{row['username']}"[:32],
        description=f"Бот @{row['username']} работает 30 дней. Продлевается автоматически, отменить можно в любой момент "
                    f"в настройках Telegram.",
        payload=f"bot:{row['id']}", currency="XTR",
        prices=[LabeledPrice(label="30 дней", amount=PRICE_STARS)],
        subscription_period=SUB_PERIOD)


async def pay_markup(row) -> InlineKeyboardMarkup:
    url = await invoice_link(row)
    return InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
        text=f"⭐️ Оплатить {PRICE_STARS} звёзд / 30 дней", url=url)]])


ADMIN_BOT: Bot = None  # type: ignore


async def notify_admin(text: str):
    """Уведомления владельцу фабрики: в бот-админку, если он подключён, иначе в саму фабрику."""
    if not ADMIN_ID:
        return
    for b in ([ADMIN_BOT] if ADMIN_BOT else []) + [FACTORY_BOT]:
        try:
            await b.send_message(ADMIN_ID, text, disable_web_page_preview=True)
            return
        except TelegramAPIError:
            continue  # админка ещё не запущена (/start) — шлём через фабрику


# --------------------------------------------------------------- кто пользуется фабрикой

LANGS = {"ru": "русский", "uk": "украинский", "be": "белорусский", "kk": "казахский", "es": "испанский",
         "ca": "каталанский", "en": "английский", "de": "немецкий", "fr": "французский", "it": "итальянский",
         "pt": "португальский", "pl": "польский", "tr": "турецкий", "uz": "узбекский", "ar": "арабский"}
PLATFORMS = {"ios": "📱 iPhone / iPad", "android": "🤖 Android", "android_x": "🤖 Android",
             "tdesktop": "💻 компьютер (Telegram Desktop)", "macos": "💻 Mac", "weba": "🌐 Telegram Web",
             "webk": "🌐 Telegram Web", "web": "🌐 Telegram Web", "unigram": "💻 Windows (Unigram)"}


def user_line(u) -> str:
    name = esc(" ".join(x for x in (u.first_name, u.last_name) if x) or "без имени")
    link = f'<a href="tg://user?id={u.id}">{name}</a>'
    extra = [f"@{esc(u.username)}" if u.username else None, f"ID <code>{u.id}</code>"]
    return link + " · " + " · ".join(x for x in extra if x)


async def seen_user(u, platform: str = None):
    """Запоминает пользователя фабрики; новых и новые устройства сообщает в админку."""
    if not u or u.is_bot:
        return
    now = local_now().isoformat(sep=" ")[:16]
    row = DBI.q("SELECT * FROM fusers WHERE user_id=?", u.id)
    name = " ".join(x for x in (u.first_name, u.last_name) if x)
    if not row:
        DBI.x("INSERT INTO fusers(user_id, name, username, lang, premium, first_seen, last_seen) VALUES(?,?,?,?,?,?,?)",
              u.id, name, u.username, u.language_code, 1 if u.is_premium else 0, now, now)
        lang = LANGS.get((u.language_code or "")[:2], u.language_code or "не указан")
        total = DBI.q("SELECT COUNT(*) n FROM fusers")[0]["n"]
        await notify_admin(f"👋 <b>Новый пользователь</b> (всего: {total})\n{user_line(u)}\n"
                           f"Язык Telegram: {esc(lang)}" + (" · ⭐️ Premium" if u.is_premium else ""))
    else:
        DBI.x("UPDATE fusers SET name=?, username=?, last_seen=? WHERE user_id=?", name, u.username, now, u.id)
    if platform:
        platform = re.sub(r"[^\w]", "", platform)[:20]
        day = now[:10]
        r = DBI.q("SELECT platform, platform_day FROM fusers WHERE user_id=?", u.id)[0]
        if r["platform"] != platform or r["platform_day"] != day:
            DBI.x("UPDATE fusers SET platform=?, platform_day=? WHERE user_id=?", platform, day, u.id)
            await notify_admin(f"📲 Открыл приложение фабрики: {PLATFORMS.get(platform, esc(platform))}\n{user_line(u)}")


class SeenMiddleware(BaseMiddleware):
    async def __call__(self, handler, event, data):
        try:
            await seen_user(getattr(event, "from_user", None))
        except Exception:
            log.exception("seen")
        return await handler(event, data)


def check_init_data(init_data: str, token: str):
    """Проверяет подпись данных мини-приложения Telegram. Возвращает dict пользователя или None."""
    try:
        pairs = dict(parse_qsl(init_data, keep_blank_values=True))
        got = pairs.pop("hash", "")
        check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
        secret = hmac.new(b"WebAppData", token.encode(), hashlib.sha256).digest()
        if not hmac.compare_digest(hmac.new(secret, check.encode(), hashlib.sha256).hexdigest(), got):
            return None
        if abs(datetime.now(timezone.utc).timestamp() - int(pairs.get("auth_date", 0))) > 86400:
            return None
        return json.loads(pairs.get("user", "null"))
    except Exception:
        return None


def factory_webapp_url() -> str:
    url = FACTORY_WEBAPP_URL
    if PUBLIC_URL.startswith("https://"):
        url += ("&" if "?" in url else "?") + "api=" + quote(PUBLIC_URL, safe="")
    return url


def stats_text() -> str:
    now = local_now().isoformat(sep=" ")[:16]
    month = local_now().strftime("%Y-%m")
    today = now[:10]
    bots = DBI.q("SELECT * FROM bots")
    paid_ids = {r["bot_id"] for r in DBI.q("SELECT DISTINCT bot_id FROM payments WHERE bot_id>0")}
    apk_done = DBI.q("SELECT COUNT(*) n FROM apk_orders WHERE status='done' AND kind='apk'")[0]["n"]
    pwa_done = DBI.q("SELECT COUNT(*) n FROM apk_orders WHERE status='done' AND kind='pwa'")[0]["n"]
    susp = sum(1 for b in bots if b["suspended"])
    paying = sum(1 for b in bots if b["id"] in paid_ids and not b["suspended"] and (b["paid_until"] or "") > now)
    trial = sum(1 for b in bots if b["id"] not in paid_ids and not b["suspended"])
    owners = len({b["owner_id"] for b in bots})
    users = DBI.q("SELECT COUNT(*) n FROM users")[0]["n"]
    fu = DBI.q("SELECT COUNT(*) n FROM fusers")[0]["n"]
    fu_new = DBI.q("SELECT COUNT(*) n FROM fusers WHERE first_seen LIKE ?", today + "%")[0]["n"]
    fu_act = DBI.q("SELECT COUNT(*) n FROM fusers WHERE last_seen LIKE ?", today + "%")[0]["n"]
    plats = DBI.q("SELECT platform, COUNT(*) n FROM fusers WHERE platform IS NOT NULL GROUP BY platform ORDER BY n DESC")
    plat_txt = ", ".join(f"{PLATFORMS.get(r['platform'], r['platform'])}: {r['n']}" for r in plats) or "пока нет данных"
    st_m = DBI.q("SELECT COALESCE(SUM(stars),0) s FROM payments WHERE created LIKE ?", month + "%")[0]["s"]
    st_all = DBI.q("SELECT COALESCE(SUM(stars),0) s FROM payments")[0]["s"]
    return (f"📊 <b>Фабрика</b>\n"
            f"👥 Пользователей: {fu} (сегодня новых: {fu_new}, заходили: {fu_act})\n"
            f"📲 Устройства: {plat_txt}\n\n"
            f"🤖 Ботов: {len(bots)} (работают сейчас: {len(RUNNING)})\n"
            f"Владельцев: {owners}\nКлиентов во всех ботах: {users}\n\n"
            f"💳 Платят: {paying}\n🎁 Бесплатный период: {trial}\n⛔️ Приостановлены: {susp}\n"
            f"📦 APK сделано: {apk_done}\n🍏 Ссылок для iPhone: {pwa_done}\n\n"
            f"⭐️ Звёзд за этот месяц: {st_m} (≈ ${st_m * 0.013:.0f})\n⭐️ Всего: {st_all} (≈ ${st_all * 0.013:.0f})\n\n"
            "Вывести звёзды: профиль бота фабрики → «Звёзды» → вывод через Fragment.")


# --------------------------------------------------------------- автопостинг в канал (черновик → одобрение → пост)

def ap_bot():
    return ADMIN_BOT or FACTORY_BOT


def ap_enabled() -> bool:
    return bool(CHANNEL_ID and ADMIN_ID)


AP_LOCK = asyncio.Lock()
AP_DIR = "autopost"


def ap_markup(did: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="✅ Опубликовать", callback_data=f"ap:pub:{did}")],
        [InlineKeyboardButton(text="✏️ Переписать", callback_data=f"ap:re:{did}"),
         InlineKeyboardButton(text="🔄 Другая новость", callback_data=f"ap:new:{did}")],
        [InlineKeyboardButton(text="⏭ Пропустить", callback_data=f"ap:skip:{did}")]])


async def ap_make_draft(rewrite_of: int = None):
    """Готовит черновик поста и присылает владельцу на одобрение."""
    import autopost
    async with AP_LOCK:
        seen = {r["link"] for r in DBI.q("SELECT link FROM ap_seen")}
        if rewrite_of:
            old = DBI.q("SELECT * FROM ap_drafts WHERE id=?", rewrite_of)[0]
            news = [{"title": old["source_title"], "summary": old["text"], "link": old["link"]}]
            post = await autopost.write_post(ai_request, news, autopost.REWRITE_HINT)
        else:
            news = await autopost.fetch_news(seen)
            if not news:
                return await notify_admin("📰 Автопостинг: свежих новостей пока нет, попробую в следующий раз.")
            post = await autopost.write_post(ai_request, news)
        img = await autopost.make_image(post, CHANNEL_ID, GEMINI_API_KEY, GEMINI_IMAGE_MODEL)
        DBI.x("INSERT OR IGNORE INTO ap_seen(link, created) VALUES(?,?)", post["link"], local_now().isoformat(sep=" ")[:16])
        did = DBI.x("INSERT INTO ap_drafts(link, source_title, headline, text, image_prompt, created) VALUES(?,?,?,?,?,?)",
                    post["link"], post["source_title"], post["headline"], post["text"], post["image_prompt"],
                    local_now().isoformat(sep=" ")[:16])
        os.makedirs(AP_DIR, exist_ok=True)
        with open(os.path.join(AP_DIR, f"draft_{did}.png"), "wb") as f:
            f.write(img)
        await ap_bot().send_photo(ADMIN_ID, BufferedInputFile(img, "post.png"),
                                  caption=autopost.caption(post, CHANNEL_ID), reply_markup=ap_markup(did))
        # старые картинки черновиков не копим
        for name in sorted(os.listdir(AP_DIR))[:-60]:
            try:
                os.remove(os.path.join(AP_DIR, name))
            except OSError:
                pass


async def ap_safe_draft(rewrite_of: int = None):
    try:
        await ap_make_draft(rewrite_of)
    except Exception as e:
        log.exception("autopost draft")
        await notify_admin(f"⚠️ Автопостинг: не получилось подготовить пост ({esc(type(e).__name__)}: {esc(str(e)[:150])})")


async def autopost_loop():
    """Каждую минуту проверяет расписание AUTOPOST_TIMES и готовит черновики."""
    while True:
        try:
            if ap_enabled():
                now = local_now()
                hm = now.strftime("%H:%M")
                if hm in AUTOPOST_TIMES:
                    key = "ap:" + now.strftime("%Y-%m-%d ") + hm
                    if not DBI.q("SELECT 1 FROM kv WHERE k=?", key):
                        DBI.x("INSERT INTO kv(k, v) VALUES(?, '1')", key)
                        asyncio.create_task(ap_safe_draft())
        except Exception:
            log.exception("autopost loop")
        await asyncio.sleep(30)


def autopost_router() -> Router:
    r = Router()
    r.message.filter(F.from_user.id == ADMIN_ID)
    r.callback_query.filter(F.from_user.id == ADMIN_ID)

    @r.message(Command("post"))
    async def ap_now(m: Message):
        if not ap_enabled():
            return await m.answer("Сначала укажите канал в settings.txt: <code>CHANNEL_ID=@ваш_канал</code> "
                                  "и перезапустите фабрику.")
        await m.answer("⏳ Ищу свежую новость и пишу пост…")
        asyncio.create_task(ap_safe_draft())

    @r.message(Command("autopost"))
    async def ap_status(m: Message):
        await m.answer(f"📰 <b>Автопостинг</b>\nКанал: {esc(CHANNEL_ID or 'не указан')}\n"
                       f"Расписание: {', '.join(AUTOPOST_TIMES) or 'выключено'}\n"
                       f"Картинки: {'ИИ (Gemini)' if GEMINI_API_KEY else 'карточки'}\n\n"
                       "/post — подготовить пост прямо сейчас")

    async def draft_of(c: CallbackQuery):
        try:
            did = int(c.data.split(":")[2])
        except (IndexError, ValueError):
            return None
        rows = DBI.q("SELECT * FROM ap_drafts WHERE id=?", did)
        return rows[0] if rows else None

    async def close(c: CallbackQuery, note: str):
        try:
            await c.message.edit_reply_markup(reply_markup=None)
        except TelegramAPIError:
            pass
        await c.message.answer(note, disable_web_page_preview=True)

    @r.callback_query(F.data.startswith("ap:pub:"))
    async def ap_pub(c: CallbackQuery):
        import autopost
        d = await draft_of(c)
        if not d or d["status"] != "new":
            return await c.answer("Этот черновик уже обработан", show_alert=True)
        path = os.path.join(AP_DIR, f"draft_{d['id']}.png")
        try:
            msg = await ap_bot().send_photo(CHANNEL_ID, FSInputFile(path) if os.path.exists(path) else
                                            BufferedInputFile(autopost.card_png(d["headline"], CHANNEL_ID), "p.png"),
                                            caption=autopost.caption(dict(d), CHANNEL_ID))
        except TelegramAPIError as e:
            return await c.answer(f"Не опубликовалось: {str(e)[:150]}. Бот должен быть админом канала.",
                                  show_alert=True)
        DBI.x("UPDATE ap_drafts SET status='published' WHERE id=?", d["id"])
        link = f"https://t.me/{CHANNEL_ID.lstrip('@')}/{msg.message_id}" if CHANNEL_ID.startswith("@") else ""
        await close(c, "✅ Опубликовано" + (f": {link}" if link else ""))
        await c.answer()

    @r.callback_query(F.data.startswith("ap:skip:"))
    async def ap_skip(c: CallbackQuery):
        d = await draft_of(c)
        if d and d["status"] == "new":
            DBI.x("UPDATE ap_drafts SET status='skipped' WHERE id=?", d["id"])
        await close(c, "⏭ Пропущено")
        await c.answer()

    @r.callback_query(F.data.startswith("ap:re:"))
    async def ap_re(c: CallbackQuery):
        d = await draft_of(c)
        if not d or d["status"] != "new":
            return await c.answer("Этот черновик уже обработан", show_alert=True)
        DBI.x("UPDATE ap_drafts SET status='rewritten' WHERE id=?", d["id"])
        await close(c, "✏️ Переписываю…")
        asyncio.create_task(ap_safe_draft(rewrite_of=d["id"]))
        await c.answer()

    @r.callback_query(F.data.startswith("ap:new:"))
    async def ap_new(c: CallbackQuery):
        d = await draft_of(c)
        if d and d["status"] == "new":
            DBI.x("UPDATE ap_drafts SET status='skipped' WHERE id=?", d["id"])
        await close(c, "🔄 Ищу другую новость…")
        asyncio.create_task(ap_safe_draft())
        await c.answer()

    return r


def admin_router() -> Router:
    """Бот-админка: только для владельца (ADMIN_ID)."""
    r = Router()
    r.message.filter(F.from_user.id == ADMIN_ID)

    @r.message(CommandStart())
    async def a_start(m: Message):
        await m.answer("🛠 <b>Админка фабрики подключена.</b>\n\nСюда приходят: новые пользователи, устройства "
                       "(когда открывают приложение фабрики), новые боты, оплаты, заказы приложений и вопросы по оплате.\n\n"
                       "/stats — статистика\n/users — последние пользователи\n"
                       "/post — подготовить пост для канала\n/autopost — настройки автопостинга")

    @r.message(Command("stats"))
    async def a_stats(m: Message):
        await m.answer(stats_text())

    @r.message(Command("users"))
    async def a_users(m: Message):
        rows = DBI.q("SELECT * FROM fusers ORDER BY last_seen DESC LIMIT 20")
        if not rows:
            return await m.answer("Пока никого.")
        lines = []
        for u in rows:
            nm = esc(u["name"] or "без имени") + (f" @{esc(u['username'])}" if u["username"] else "")
            dev = PLATFORMS.get(u["platform"] or "", "")
            lines.append(f"• {nm} — {u['last_seen'][5:16]}" + (f" · {dev}" if dev else ""))
        await m.answer("👥 <b>Последние 20 пользователей</b>\n" + "\n".join(lines))

    @r.message()
    async def a_other(m: Message):
        await m.answer("/stats — статистика\n/users — последние пользователи\n/post — пост для канала\n"
                       "/autopost — настройки автопостинга")

    return r


def suspend_router(cb: "ChildBot") -> Router:
    """Если подписка не оплачена, бот отвечает только заглушкой. Данные и настройки сохраняются."""
    r = Router()

    async def suspended(_event) -> bool:  # async: проверка идёт в основном потоке, где открыта база
        return is_suspended(cb.id)

    @r.message(suspended)
    async def stub(m: Message):
        if m.from_user and m.from_user.id == cb.owner_id:
            return await m.answer("⛔️ Бот приостановлен: закончилась подписка. Оплатите её в @"
                                  f"{esc(FACTORY_NAME)} → «Мои боты» → «💳 Подписка», и бот сразу заработает.")
        await m.answer("Бот временно недоступен. Попробуйте позже 🙏")

    @r.callback_query(suspended)
    async def stub_cb(c: CallbackQuery):
        await c.answer("Бот временно недоступен", show_alert=True)

    return r


FACTORY_NAME = "фабрике"


async def billing_loop():
    """Раз в час: напоминание за 3 дня до конца, отключение после окончания оплаченного периода."""
    while True:
        try:
            if billing_on():
                now = local_now()
                for row in DBI.q("SELECT * FROM bots"):
                    if is_free_owner(row["owner_id"]):
                        continue
                    until = paid_until(row)
                    left = until - now
                    if until <= now and not row["suspended"]:
                        DBI.x("UPDATE bots SET suspended=1 WHERE id=?", row["id"])
                        try:
                            await FACTORY_BOT.send_message(
                                row["owner_id"],
                                f"⛔️ Подписка на @{esc(row['username'])} закончилась, бот приостановлен.\n"
                                "Все настройки, записи и заказы сохранены — после оплаты бот сразу заработает.",
                                reply_markup=await pay_markup(row))
                        except TelegramAPIError:
                            pass
                        await notify_admin(f"⛔️ @{esc(row['username'])} приостановлен (нет оплаты).")
                    elif timedelta(0) < left <= timedelta(days=3) and not row["warned"]:
                        DBI.x("UPDATE bots SET warned=1 WHERE id=?", row["id"])
                        try:
                            await FACTORY_BOT.send_message(
                                row["owner_id"],
                                f"⏳ Бот @{esc(row['username'])} работает до {until:%d.%m.%Y %H:%M}.\n"
                                f"Чтобы он не отключился, оформите подписку: {PRICE_STARS} ⭐️ за 30 дней, "
                                "дальше продлевается сама.",
                                reply_markup=await pay_markup(row))
                        except TelegramAPIError:
                            pass
        except Exception:
            log.exception("billing loop")
        await asyncio.sleep(3600)


async def backup_loop():
    """Раз в сутки сохраняет копию базы в папку backups/ и удаляет копии старше BACKUP_DAYS дней."""
    while True:
        try:
            if BACKUP_DAYS > 0:
                os.makedirs("backups", exist_ok=True)
                path = os.path.join("backups", f"factory-{local_now():%Y-%m-%d}.db")
                if not os.path.exists(path):
                    dst = sqlite3.connect(path)
                    DBI.c.backup(dst)
                    dst.close()
                    os.chmod(path, 0o600)
                    log.info("backup saved: %s", path)
                files = sorted(f for f in os.listdir("backups") if f.startswith("factory-") and f.endswith(".db"))
                for f in files[:-BACKUP_DAYS]:
                    os.remove(os.path.join("backups", f))
        except Exception:
            log.exception("backup loop")
        await asyncio.sleep(6 * 3600)


def child_router(cb: ChildBot) -> Router:
    r = Router()

    def cfg():
        return cb.cfg

    def is_owner(uid: int) -> bool:
        return uid == cb.owner_id

    # ---- start / info
    @r.message(CommandStart())
    async def start(m: Message, state: FSMContext):
        await state.clear()
        DBI.x("INSERT OR IGNORE INTO users(bot_id, user_id) VALUES(?,?)", cb.id, m.from_user.id)
        text = esc(cfg()["welcome"])
        if is_owner(m.from_user.id):
            text += ("\n\n<i>Вы владелец. Команды: /admin — записи и заказы, "
                     "/send — рассылка всем клиентам.</i>")
        await m.answer(text, reply_markup=menu_for(cfg()))
        wm = webapp_markup(cfg())
        if wm:
            await m.answer("Откройте наше приложение 👇", reply_markup=wm)

    @r.message(F.text == BTN_CONTACTS)
    async def contacts(m: Message):
        c = cfg()
        lines = [f"<b>{esc(c['business_name'])}</b>"]
        if c["address"]:
            lines.append(f"📍 {esc(c['address'])}")
        if c["phone"]:
            lines.append(f"📞 {esc(c['phone'])}")
        if "booking" in c["modules"]:
            lines.append("")
            for i, d in enumerate(DAYS):
                v = c["schedule"][d]
                lines.append(f"{RU_DAYS[i]}: {v[0]}–{v[1]}" if v else f"{RU_DAYS[i]}: выходной")
        await m.answer("\n".join(lines))

    @r.message(F.text == BTN_FAQ)
    async def faq(m: Message):
        rows = [[(f["q"][:60], f"faq:{i}")] for i, f in enumerate(cfg()["faq"])]
        await m.answer("Выберите вопрос:", reply_markup=ikb(rows))

    @r.callback_query(F.data.startswith("faq:"))
    async def faq_answer(c: CallbackQuery):
        i = int(c.data.split(":")[1])
        f = cfg()["faq"]
        if 0 <= i < len(f):
            await c.message.answer(f"<b>{esc(f[i]['q'])}</b>\n{esc(f[i]['a'])}")
        await c.answer()

    @r.message(F.text == BTN_PRICES)
    async def prices(m: Message):
        lines = ["<b>Услуги и цены</b>"]
        lines += [f"• {esc(s['name'])} — {s['price']} ₽ ({s['duration_min']} мин)" for s in cfg()["services"]]
        await m.answer("\n".join(lines))

    # ---- booking
    @r.message(F.text == BTN_BOOK)
    async def book_start(m: Message, state: FSMContext):
        if "booking" not in cfg()["modules"]:
            return
        await state.set_state(Book.service)
        rows = [[(f"{s['name']} — {s['price']} ₽", f"svc:{i}")] for i, s in enumerate(cfg()["services"])]
        await m.answer("Выберите услугу:", reply_markup=ikb(rows))

    async def show_days(c: CallbackQuery, state: FSMContext):
        data = await state.get_data()
        svc = cfg()["services"][data["svc"]]
        now = local_now()
        rows, row = [], []
        for k in range(14):
            d = now.date() + timedelta(days=k)
            if free_slots(cfg(), existing_on(cb.id, d), d, svc["duration_min"], now):
                row.append((f"{RU_DAYS[d.weekday()]} {d.day:02d}.{d.month:02d}", f"day:{d.isoformat()}"))
                if len(row) == 3:
                    rows.append(row)
                    row = []
        if row:
            rows.append(row)
        if not rows:
            await c.message.edit_text("На ближайшие 2 недели свободного времени нет. Позвоните нам, пожалуйста.")
            await state.clear()
            return
        await state.set_state(Book.day)
        await c.message.edit_text(f"<b>{esc(svc['name'])}</b>\nВыберите день:", reply_markup=ikb(rows))

    @r.callback_query(Book.service, F.data.startswith("svc:"))
    async def book_service(c: CallbackQuery, state: FSMContext):
        i = int(c.data.split(":")[1])
        if not 0 <= i < len(cfg()["services"]):
            return await c.answer()
        await state.update_data(svc=i)
        await show_days(c, state)
        await c.answer()

    @r.callback_query(Book.day, F.data.startswith("day:"))
    async def book_day(c: CallbackQuery, state: FSMContext):
        d = date.fromisoformat(c.data.split(":", 1)[1])
        data = await state.get_data()
        svc = cfg()["services"][data["svc"]]
        slots = free_slots(cfg(), existing_on(cb.id, d), d, svc["duration_min"], local_now())
        if not slots:
            await c.answer("Это время уже заняли, выберите другой день", show_alert=True)
            return await show_days(c, state)
        await state.update_data(day=d.isoformat())
        await state.set_state(Book.time)
        rows = [[(t, f"t:{t}") for t in slots[i:i + 4]] for i in range(0, len(slots), 4)]
        rows.append([("← Другой день", "back:days")])
        await c.message.edit_text(f"<b>{esc(svc['name'])}</b>, {RU_DAYS[d.weekday()]} {d.day:02d}.{d.month:02d}\n"
                                  "Выберите время:", reply_markup=ikb(rows))
        await c.answer()

    @r.callback_query(Book.time, F.data == "back:days")
    async def book_back(c: CallbackQuery, state: FSMContext):
        await show_days(c, state)
        await c.answer()

    @r.callback_query(Book.time, F.data.startswith("t:"))
    async def book_time(c: CallbackQuery, state: FSMContext):
        await state.update_data(time=c.data[2:])
        await state.set_state(Book.name)
        await c.message.edit_text(f"Время {esc(c.data[2:])}. Как вас зовут?")
        await c.answer()

    @r.message(Book.name, F.text)
    async def book_name(m: Message, state: FSMContext):
        await state.update_data(name=m.text.strip()[:60])
        await state.set_state(Book.phone)
        kb = ReplyKeyboardMarkup(keyboard=[[KeyboardButton(text="📱 Отправить номер", request_contact=True)]],
                                 resize_keyboard=True, one_time_keyboard=True)
        await m.answer("Ваш номер телефона? Нажмите кнопку или напишите его.", reply_markup=kb)

    @r.message(Book.phone)
    async def book_phone(m: Message, state: FSMContext):
        phone = m.contact.phone_number if m.contact else (m.text or "")
        if len(re.sub(r"\D", "", phone)) < 7:
            return await m.answer("Не похоже на номер. Напишите номер телефона цифрами.")
        data = await state.get_data()
        svc = cfg()["services"][data["svc"]]
        d = date.fromisoformat(data["day"])
        now = local_now()
        if data["time"] not in free_slots(cfg(), existing_on(cb.id, d), d, svc["duration_min"], now):
            await state.clear()
            return await m.answer("Пока вы заполняли, это время заняли. Нажмите «Записаться» и выберите другое.",
                                  reply_markup=menu_for(cfg()))
        start_dt = datetime.fromisoformat(f"{data['day']} {data['time']}")
        left = start_dt - now
        DBI.x("INSERT INTO bookings(bot_id, client_id, client_name, phone, service, start, duration_min, r24, r2) "
              "VALUES(?,?,?,?,?,?,?,?,?)",
              cb.id, m.from_user.id, data["name"], phone[:30], svc["name"], start_dt.isoformat(sep=" "),
              svc["duration_min"], 1 if left < timedelta(hours=24) else 0, 1 if left < timedelta(hours=2) else 0)
        await state.clear()
        when = f"{RU_DAYS[d.weekday()]} {d.day:02d}.{d.month:02d} в {data['time']}"
        await m.answer(f"✅ Вы записаны: <b>{esc(svc['name'])}</b>, {when}.\nМы напомним накануне и за 2 часа.",
                       reply_markup=menu_for(cfg()))
        await cb.notify_owner(f"🆕 Новая запись: {esc(svc['name'])}, {when}\n{esc(data['name'])}, {esc(phone)}")

    @r.message(F.text == BTN_MINE)
    async def mine(m: Message):
        rows = DBI.q("SELECT * FROM bookings WHERE bot_id=? AND client_id=? AND status='active' AND start>=? "
                     "ORDER BY start", cb.id, m.from_user.id, local_now().isoformat(sep=" ")[:16])
        if not rows:
            return await m.answer("У вас нет предстоящих записей.")
        for b in rows:
            await m.answer(f"{esc(b['service'])}, {b['start'][:16]}",
                           reply_markup=ikb([[("Отменить запись", f"cancel:{b['id']}")]]))

    @r.callback_query(F.data.startswith("cancel:"))
    async def cancel(c: CallbackQuery):
        bid = int(c.data.split(":")[1])
        rows = DBI.q("SELECT * FROM bookings WHERE id=? AND bot_id=?", bid, cb.id)
        if not rows or rows[0]["status"] != "active":
            return await c.answer("Запись уже отменена")
        b = rows[0]
        if c.from_user.id not in (b["client_id"], cb.owner_id):
            return await c.answer()
        DBI.x("UPDATE bookings SET status='cancelled' WHERE id=?", bid)
        await c.message.edit_text(f"❌ Отменено: {esc(b['service'])}, {b['start'][:16]}")
        if c.from_user.id == cb.owner_id:
            try:
                await cb.bot.send_message(b["client_id"], f"Ваша запись на {b['start'][:16]} отменена. "
                                                          "Запишитесь, пожалуйста, на другое время.")
            except TelegramAPIError:
                pass
        else:
            await cb.notify_owner(f"❌ Клиент отменил запись: {esc(b['service'])}, {b['start'][:16]}, "
                                  f"{esc(b['client_name'])}")
        await c.answer()

    # ---- catalog
    @r.message(F.text == BTN_CATALOG)
    async def catalog(m: Message):
        items = cfg()["catalog"]
        rows = [[(f"{it['name']} — {it['price']} ₽", f"item:{i}")] for i, it in enumerate(items)]
        await m.answer("Каталог. Нажмите на товар, чтобы добавить в корзину:", reply_markup=ikb(rows))

    @r.callback_query(F.data.startswith("item:"))
    async def add_item(c: CallbackQuery):
        i = int(c.data.split(":")[1])
        items = cfg()["catalog"]
        if not 0 <= i < len(items):
            return await c.answer()
        cart = cb.carts.setdefault(c.from_user.id, {})
        cart[i] = cart.get(i, 0) + 1
        await c.answer(f"Добавлено: {items[i]['name']} (в корзине {cart[i]} шт.)")

    def cart_text(uid):
        items = cfg()["catalog"]
        cart = {i: q for i, q in cb.carts.get(uid, {}).items() if 0 <= i < len(items)}
        lines, total = [], 0
        for i, q in cart.items():
            s = items[i]["price"] * q
            total += s
            lines.append(f"• {items[i]['name']} × {q} = {s} ₽")
        return lines, total

    @r.message(F.text == BTN_CART)
    async def cart(m: Message):
        lines, total = cart_text(m.from_user.id)
        if not lines:
            return await m.answer("Корзина пуста. Откройте каталог.")
        await m.answer("<b>Корзина</b>\n" + esc("\n".join(lines)) + f"\n\nИтого: <b>{total} ₽</b>",
                       reply_markup=ikb([[("Оформить заказ", "checkout")], [("Очистить", "clear")]]))

    @r.callback_query(F.data == "clear")
    async def clear(c: CallbackQuery):
        cb.carts.pop(c.from_user.id, None)
        await c.message.edit_text("Корзина очищена.")
        await c.answer()

    @r.callback_query(F.data == "checkout")
    async def checkout(c: CallbackQuery, state: FSMContext):
        if not cart_text(c.from_user.id)[0]:
            return await c.answer("Корзина пуста")
        await state.set_state(Order.name)
        await c.message.answer("Как вас зовут?")
        await c.answer()

    @r.message(Order.name, F.text)
    async def order_name(m: Message, state: FSMContext):
        await state.update_data(name=m.text.strip()[:60])
        await state.set_state(Order.phone)
        kb = ReplyKeyboardMarkup(keyboard=[[KeyboardButton(text="📱 Отправить номер", request_contact=True)]],
                                 resize_keyboard=True, one_time_keyboard=True)
        await m.answer("Ваш номер телефона?", reply_markup=kb)

    @r.message(Order.phone)
    async def order_phone(m: Message, state: FSMContext):
        phone = m.contact.phone_number if m.contact else (m.text or "")
        if len(re.sub(r"\D", "", phone)) < 7:
            return await m.answer("Не похоже на номер. Напишите номер телефона цифрами.")
        await state.update_data(phone=phone[:30])
        await state.set_state(Order.address)
        note = cfg()["order_note"]
        await m.answer((esc(note) + "\n\n" if note else "") +
                       "Напишите адрес доставки или «самовывоз» и комментарий к заказу.")

    @r.message(Order.address, F.text)
    async def order_address(m: Message, state: FSMContext):
        data = await state.get_data()
        lines, total = cart_text(m.from_user.id)
        if not lines:
            await state.clear()
            return await m.answer("Корзина пуста.", reply_markup=menu_for(cfg()))
        oid = DBI.x("INSERT INTO orders(bot_id, client_id, client_name, phone, address, items, total, created) "
                    "VALUES(?,?,?,?,?,?,?,?)", cb.id, m.from_user.id, data["name"], data["phone"],
                    m.text[:300], "\n".join(lines), total, local_now().isoformat(sep=" ")[:16])
        cb.carts.pop(m.from_user.id, None)
        await state.clear()
        await m.answer(f"✅ Заказ №{oid} принят, сумма {total} ₽. Мы скоро свяжемся с вами.",
                       reply_markup=menu_for(cfg()))
        await cb.notify_owner(f"🛒 Новый заказ №{oid} на {total} ₽\n{esc(chr(10).join(lines))}\n"
                              f"{esc(data['name'])}, {esc(data['phone'])}\n{esc(m.text[:300])}")

    # ---- owner tools
    @r.message(Command("admin"))
    async def admin(m: Message):
        if not is_owner(m.from_user.id):
            return
        now = local_now()
        rows = DBI.q("SELECT * FROM bookings WHERE bot_id=? AND status='active' AND start>=? AND start<? "
                     "ORDER BY start", cb.id, now.isoformat(sep=" ")[:16],
                     (now + timedelta(days=7)).isoformat(sep=" ")[:16])
        orders = DBI.q("SELECT * FROM orders WHERE bot_id=? ORDER BY id DESC LIMIT 10", cb.id)
        users = DBI.q("SELECT COUNT(*) AS n FROM users WHERE bot_id=?", cb.id)[0]["n"]
        await m.answer(f"Клиентов в боте: {users}\nЗаписей на 7 дней: {len(rows)}\nПоследних заказов: {len(orders)}")
        for b in rows[:30]:
            await m.answer(f"{b['start'][:16]} — {esc(b['service'])}\n{esc(b['client_name'])}, {esc(b['phone'])}",
                           reply_markup=ikb([[("Отменить", f"cancel:{b['id']}")]]))
        for o in orders:
            await m.answer(f"Заказ №{o['id']} от {o['created']}, {o['total']} ₽\n{esc(o['items'])}\n"
                           f"{esc(o['client_name'])}, {esc(o['phone'])}\n{esc(o['address'])}")

    @r.message(Command("send"))
    async def send_start(m: Message, state: FSMContext):
        if not is_owner(m.from_user.id):
            return
        await state.set_state(Owner.broadcast)
        await m.answer("Напишите сообщение для рассылки всем клиентам бота (или /cancel).")

    @r.message(Command("cancel"))
    async def cancel_cmd(m: Message, state: FSMContext):
        await state.clear()
        await m.answer("Отменено.", reply_markup=menu_for(cfg()))

    @r.message(Owner.broadcast, F.text)
    async def send_do(m: Message, state: FSMContext):
        await state.clear()
        users = DBI.q("SELECT user_id FROM users WHERE bot_id=?", cb.id)
        ok = 0
        for u in users:
            try:
                await cb.bot.send_message(u["user_id"], esc(m.text))
                ok += 1
            except TelegramAPIError:
                pass
            await asyncio.sleep(0.05)
        await m.answer(f"Разослано: {ok} из {len(users)}.")

    # ---- ИИ-консультант (регистрируется последним: кнопки меню важнее)
    @r.message(F.text == BTN_AI)
    async def ai_start(m: Message, state: FSMContext):
        if not (AI_API_KEY and cfg().get("ai_chat", True)):
            return
        await state.set_state(AskAI.chat)
        cb.ai_hist.pop(m.from_user.id, None)
        await m.answer("Задайте вопрос — отвечу как администратор "
                       f"{esc(cfg()['business_name'])}. Чтобы закончить, нажмите любую кнопку меню.")

    @r.message(AskAI.chat, F.text)
    async def ai_chat(m: Message):
        await consult(m, m.text)

    @r.message(F.voice)
    async def ai_voice(m: Message, state: FSMContext):
        if not (VOICE and AI_API_KEY and cfg().get("ai_chat", True)):
            return await m.answer("Голосовые я пока не понимаю, напишите текстом 🙂")
        text = await heard(m)
        if text:
            await state.set_state(AskAI.chat)
            await consult(m, text, voice=True)

    async def consult(m: Message, text: str, voice: bool = False):
        uid = m.from_user.id
        key = (uid, local_now().date())
        if not is_owner(uid) and cb.ai_used.get(key, 0) >= AI_DAILY_LIMIT:
            return await m.answer("На сегодня лимит вопросов исчерпан. Позвоните нам или загляните завтра 🙂")
        cb.ai_used[key] = cb.ai_used.get(key, 0) + 1
        hist = cb.ai_hist.setdefault(uid, [])
        hist.append({"role": "user", "content": text[:1000]})
        del hist[:-8]
        try:
            await m.bot.send_chat_action(m.chat.id, "typing")
            answer = (await ai_request(consultant_system(cfg()), hist, max_tokens=500, temperature=0.5)).strip()
        except Exception as e:
            log.warning("consultant: %s", e)
            hist.pop()
            return await m.answer("ИИ сейчас недоступен, попробуйте чуть позже.")
        answer = answer[:3500] or "Не нашёл ответа. Позвоните нам, пожалуйста."
        hist.append({"role": "assistant", "content": answer})
        await m.answer(esc(answer))
        if voice:
            await send_voice_reply(m, answer)

    return r


async def reminder_loop():
    while True:
        try:
            now = local_now()
            soon = (now + timedelta(hours=24)).isoformat(sep=" ")
            rows = DBI.q("SELECT * FROM bookings WHERE status='active' AND start>=? AND start<=? AND (r24=0 OR r2=0)",
                         now.isoformat(sep=" "), soon)
            for b in rows:
                cb = RUNNING.get(b["bot_id"])
                if not cb:
                    continue
                left = datetime.fromisoformat(b["start"]) - now
                field = None
                if left <= timedelta(hours=2) and not b["r2"]:
                    field, when = "r2", "сегодня"
                elif not b["r24"] and left > timedelta(hours=2):
                    field, when = "r24", "завтра" if datetime.fromisoformat(b["start"]).date() != now.date() else "сегодня"
                if not field:
                    continue
                try:
                    await cb.bot.send_message(
                        b["client_id"], f"⏰ Напоминаем: {when} в {b['start'][11:16]} — {esc(b['service'])}.\n"
                                        f"{esc(cb.cfg['business_name'])}. Если планы изменились, отмените запись в меню «{BTN_MINE}».")
                except TelegramAPIError:
                    pass
                DBI.x(f"UPDATE bookings SET {field}=1 WHERE id=?", b["id"])
        except Exception:
            log.exception("reminder loop")
        await asyncio.sleep(60)


# --------------------------------------------------------------- hobby bots (любительские)

HOBBY_SYSTEM = """Ты придумываешь любительского Telegram-бота по запросу человека.
Бот собирается из готовых действий (программный код не пишешь). Верни ТОЛЬКО JSON без пояснений и без ```:
{
 "kind": "hobby",
 "name": "Название бота",
 "welcome": "Приветствие, 1-3 предложения",
 "menu": [
  {"button": "🎲 Предсказание", "action": {"type": "random", "items": ["вариант 1", "вариант 2"]}},
  {"button": "🧠 Викторина", "action": {"type": "quiz", "questions": [{"q": "Вопрос?", "options": ["А", "Б", "В"], "answer": 0, "explain": "Почему так"}]}},
  {"button": "📝 Анкета", "action": {"type": "form", "fields": ["Как вас зовут?", "Сколько вам лет?"], "done": "Спасибо!"}},
  {"button": "💬 Поболтать", "action": {"type": "ai", "persona": "Ты — ... (характер, манера речи, о чём говорит)"}},
  {"button": "ℹ️ О боте", "action": {"type": "text", "text": "Текст"}},
  {"button": "📚 Разделы", "action": {"type": "submenu", "text": "Выберите раздел:", "items": [
      {"button": "Раздел 1", "action": {"type": "text", "text": "..."}}]}}
 ],
 "fallback": {"type": "ai", "persona": "..."}
}

Типы действий — только эти:
- "text": показать текст;
- "random": случайный вариант из списка (предсказания, шутки, советы, генераторы) — 15-40 вариантов;
- "quiz": викторина, 5-10 вопросов, 3-4 варианта ответа, "answer" — номер верного с нуля;
- "form": анкета, вопросы по очереди, ответы получает создатель бота;
- "ai": свободный разговор с ИИ в роли персонажа из "persona" (подробно опиши характер);
- "submenu": подменю из кнопок; внутри submenu нельзя ещё одно submenu.
"fallback" — что делать, если человек пишет текст не по кнопкам: {"type": "ai", "persona": "..."} или {"type": "text", "text": "..."}.

Правила: 2-8 кнопок меню, у каждой эмодзи в начале и не длиннее 25 символов. Все тексты на русском, живые и интересные.
Делай содержимое по-настоящему полезным и разнообразным, без повторов.
Если просят бота для мошенничества, спама, взлома, азартных игр, взрослого контента или что-то незаконное,
верни {"error": "коротко, почему нельзя"}."""

MINIAPP_SYSTEM = """Ты делаешь Telegram Mini App — одну веб-страницу, которая открывается внутри Telegram.
Верни ТОЛЬКО полный HTML-документ, от <!DOCTYPE html> до </html>, без пояснений и без ```.
Требования:
- всё в одном файле: CSS в <style>, JS в <script>; внешние файлы и библиотеки не подключай, кроме
  <script src="https://telegram.org/js/telegram-web-app.js"></script> в <head>;
- в начале скрипта: const tg = window.Telegram.WebApp; tg.ready(); tg.expand();
- цвета из темы Telegram: var(--tg-theme-bg-color), var(--tg-theme-text-color), var(--tg-theme-button-color),
  var(--tg-theme-button-text-color), var(--tg-theme-hint-color) с запасными значениями;
- удобно на телефоне: крупные кнопки, без горизонтальной прокрутки, плавные анимации;
- интерфейс на русском; данные пользователя храни в localStorage;
- никуда не отправляй данные, не делай сетевых запросов, не проси пароли, номера карт и личные данные.
Дизайн — современный и аккуратный: карточки со скруглёнными углами, мягкие тени, градиентные акценты,
крупная типографика, иконки-эмодзи, плавные анимации появления и нажатия, нижняя панель вкладок, если разделов несколько.
Сделай приложение красивым, законченным и рабочим.
Если просят фишинг, мошенничество, взлом или что-то незаконное, верни одну строку: ERROR: причина."""

PERSONA_GUARD = ("\n\nОбщие правила: отвечай по-русски, живо и по делу, обычно 1-5 предложений, без markdown. "
                 "Оставайся в роли. Не помогай с опасным, незаконным, взрослым или оскорбительным; "
                 "если просят такое, мягко откажись в стиле персонажа.")

ACTION_TYPES = ("text", "random", "quiz", "form", "ai", "submenu")


def _clean_action(a, depth=0):
    """Проверяет одно действие любительского бота и обрезает всё до безопасных пределов."""
    if not isinstance(a, dict) or a.get("type") not in ACTION_TYPES:
        return None
    t = a["type"]
    if t == "text":
        txt = str(a.get("text") or "").strip()
        return {"type": "text", "text": txt[:3500]} if txt else None
    if t == "random":
        items = [str(x)[:700] for x in (a.get("items") or []) if str(x).strip()][:60]
        return {"type": "random", "items": items} if items else None
    if t == "quiz":
        qs = []
        for q in (a.get("questions") or [])[:15]:
            if not isinstance(q, dict) or not q.get("q"):
                continue
            opts = [str(o)[:60] for o in (q.get("options") or []) if str(o).strip()][:6]
            ans = _int(q.get("answer"), 0, 0, 10)
            if len(opts) >= 2 and ans < len(opts):
                qs.append({"q": str(q["q"])[:300], "options": opts, "answer": ans,
                           "explain": str(q.get("explain") or "")[:400]})
        return {"type": "quiz", "questions": qs} if qs else None
    if t == "form":
        fields = [str(x)[:200] for x in (a.get("fields") or []) if str(x).strip()][:10]
        return {"type": "form", "fields": fields, "done": str(a.get("done") or "Спасибо! Ответы отправлены.")[:500]} if fields else None
    if t == "ai":
        persona = str(a.get("persona") or "").strip()
        return {"type": "ai", "persona": persona[:2000]} if persona else None
    if t == "submenu" and depth == 0:
        items = []
        for it in (a.get("items") or [])[:10]:
            if isinstance(it, dict) and it.get("button"):
                act = _clean_action(it.get("action"), depth + 1)
                if act:
                    items.append({"button": str(it["button"])[:40], "action": act})
        return {"type": "submenu", "text": str(a.get("text") or "Выберите:")[:500], "items": items} if items else None
    return None


def normalize_hobby(cfg: dict) -> dict:
    if not isinstance(cfg, dict):
        raise AIError("ИИ вернул настройки в неверном формате")
    if cfg.get("error"):
        raise AIError(str(cfg["error"])[:300])
    out = {"kind": "hobby",
           "business_name": str(cfg.get("name") or cfg.get("business_name") or "Мой бот")[:80],
           "welcome": str(cfg.get("welcome") or "Привет! Выбирай, что интересно 👇")[:800]}
    menu, seen = [], set()
    for it in (cfg.get("menu") or [])[:10]:
        if not isinstance(it, dict):
            continue
        btn = str(it.get("button") or "").strip()[:25]
        act = _clean_action(it.get("action"))
        if btn and act and btn not in seen and not btn.startswith("/"):
            seen.add(btn)
            menu.append({"button": btn, "action": act})
    if not menu:
        raise AIError("ИИ не смог придумать меню. Опишите бота подробнее.")
    out["menu"] = menu
    fb = _clean_action(cfg.get("fallback"), depth=1)
    out["fallback"] = fb if fb and fb["type"] in ("text", "ai", "random") else \
        {"type": "text", "text": "Выберите кнопку в меню 👇"}
    for k in ("webapp_url", "webapp_button"):
        if cfg.get(k):
            out[k] = str(cfg[k])[:300]
    return out


def is_hobby(cfg: dict) -> bool:
    return cfg.get("kind") == "hobby"


async def ai_create_hobby(description: str) -> dict:
    text = await ai_request(HOBBY_SYSTEM, [{"role": "user", "content": "Запрос: какой бот нужен:\n" + description}],
                            max_tokens=6000, temperature=0.7)
    return normalize_hobby(parse_json(text))


async def ai_edit_any(cfg: dict, change: str) -> dict:
    keep = {k: cfg[k] for k in ("webapp_url", "webapp_button") if cfg.get(k)}
    if is_hobby(cfg):
        prompt = ("Текущие настройки бота:\n" + json.dumps(cfg, ensure_ascii=False) +
                  "\n\nСоздатель просит изменить:\n" + change + "\n\nВерни полный обновлённый JSON.")
        new = normalize_hobby(parse_json(await ai_request(HOBBY_SYSTEM, [{"role": "user", "content": prompt}],
                                                          max_tokens=6000, temperature=0.5)))
    else:
        new = await ai_edit(cfg, change)
    new.update(keep)
    return new


def summary_any(cfg: dict) -> str:
    if not is_hobby(cfg):
        return summary(cfg)
    names = {"text": "текст", "random": "случайный ответ", "quiz": "викторина", "form": "анкета",
             "ai": "ИИ-персонаж", "submenu": "подменю"}
    lines = [f"<b>{esc(cfg['business_name'])}</b> (любительский бот)", "", esc(cfg["welcome"]), "", "<b>Кнопки:</b>"]
    for it in cfg["menu"]:
        a = it["action"]
        extra = ""
        if a["type"] == "quiz":
            extra = f", {len(a['questions'])} вопросов"
        elif a["type"] == "random":
            extra = f", {len(a['items'])} вариантов"
        elif a["type"] == "form":
            extra = f", {len(a['fields'])} вопросов"
        elif a["type"] == "submenu":
            extra = ": " + ", ".join(esc(x["button"]) for x in a["items"])
        lines.append(f"• {esc(it['button'])} — {names[a['type']]}{extra}")
    lines.append("")
    lines.append("На свободный текст: " + names[cfg["fallback"]["type"]])
    if cfg.get("webapp_url"):
        lines.append("Мини-приложение: подключено")
    return "\n".join(lines)


def find_action(cfg: dict, path: str):
    try:
        parts = [int(x) for x in path.split(".")]
        act = cfg["menu"][parts[0]]["action"]
        if len(parts) == 2:
            act = act["items"][parts[1]]["action"]
        return act
    except (ValueError, IndexError, KeyError, TypeError):
        return None


class HobbyForm(StatesGroup):
    field = State()


class HobbyChat(StatesGroup):
    chat = State()


def webapp_markup(cfg: dict):
    if not cfg.get("webapp_url"):
        return None
    return InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
        text=cfg.get("webapp_button") or "📱 Открыть приложение", web_app=WebAppInfo(url=cfg["webapp_url"]))]])


def hobby_router(cb: "ChildBot") -> Router:
    r = Router()

    def cfg():
        return cb.cfg

    def menu_kb():
        btns = [KeyboardButton(text=it["button"]) for it in cfg()["menu"]]
        rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
        return ReplyKeyboardMarkup(keyboard=rows, resize_keyboard=True)

    async def ai_reply(m: Message, persona: str, key: str, text: str = None, voice: bool = False):
        uid = m.from_user.id
        day = (uid, local_now().date())
        if uid != cb.owner_id and cb.ai_used.get(day, 0) >= AI_DAILY_LIMIT:
            return await m.answer("На сегодня лимит сообщений исчерпан. Заглядывай завтра 🙂")
        cb.ai_used[day] = cb.ai_used.get(day, 0) + 1
        hist = cb.ai_hist.setdefault((uid, key), [])
        hist.append({"role": "user", "content": (text if text is not None else (m.text or ""))[:1000]})
        del hist[:-10]
        try:
            await m.bot.send_chat_action(m.chat.id, "typing")
            ans = (await ai_request(persona + PERSONA_GUARD, hist, max_tokens=600, temperature=0.8)).strip()
        except Exception as e:
            log.warning("hobby ai: %s", e)
            hist.pop()
            return await m.answer("Не получилось ответить, попробуй чуть позже.")
        ans = ans[:3500] or "…"
        hist.append({"role": "assistant", "content": ans})
        await m.answer(esc(ans))
        if voice:
            await send_voice_reply(m, ans)

    async def run(msg: Message, act: dict, path: str, state: FSMContext, uid: int):
        t = act["type"]
        if t == "text":
            await msg.answer(esc(act["text"]))
        elif t == "random":
            await msg.answer(esc(random.choice(act["items"])))
        elif t == "submenu":
            rows = [[(it["button"], f"a:{path}.{i}")] for i, it in enumerate(act["items"])]
            await msg.answer(esc(act["text"]), reply_markup=ikb(rows))
        elif t == "quiz":
            await send_question(msg, act, path, 0, 0)
        elif t == "form":
            await state.set_state(HobbyForm.field)
            await state.update_data(path=path, i=0, answers=[])
            await msg.answer(esc(act["fields"][0]))
        elif t == "ai":
            if not AI_API_KEY:
                return await msg.answer("ИИ сейчас не подключён.")
            await state.set_state(HobbyChat.chat)
            await state.update_data(path=path)
            cb.ai_hist.pop((uid, path), None)
            await msg.answer("Пиши — я слушаю 🙂 Чтобы закончить, нажми любую кнопку меню.")

    async def send_question(msg: Message, act: dict, path: str, qi: int, score: int):
        q = act["questions"][qi]
        rows = [[(o, f"qz:{path}:{qi}:{oi}:{score}")] for oi, o in enumerate(q["options"])]
        await msg.answer(f"<b>Вопрос {qi + 1} из {len(act['questions'])}</b>\n{esc(q['q'])}", reply_markup=ikb(rows))

    @r.message(CommandStart())
    async def start(m: Message, state: FSMContext):
        await state.clear()
        DBI.x("INSERT OR IGNORE INTO users(bot_id, user_id) VALUES(?,?)", cb.id, m.from_user.id)
        text = esc(cfg()["welcome"])
        if m.from_user.id == cb.owner_id:
            text += "\n\n<i>Вы создатель. /send — рассылка всем, /stats — сколько людей в боте.</i>"
        await m.answer(text, reply_markup=menu_kb())
        wm = webapp_markup(cfg())
        if wm:
            await m.answer("Есть мини-приложение 👇", reply_markup=wm)

    @r.message(Command("stats"))
    async def stats(m: Message):
        if m.from_user.id == cb.owner_id:
            n = DBI.q("SELECT COUNT(*) AS n FROM users WHERE bot_id=?", cb.id)[0]["n"]
            await m.answer(f"Людей в боте: {n}")

    @r.message(Command("send"))
    async def send_start(m: Message, state: FSMContext):
        if m.from_user.id == cb.owner_id:
            await state.set_state(Owner.broadcast)
            await m.answer("Напишите сообщение для рассылки всем (или /cancel).")

    @r.message(Command("cancel"))
    async def cancel(m: Message, state: FSMContext):
        await state.clear()
        await m.answer("Ок.", reply_markup=menu_kb())

    @r.message(Owner.broadcast, F.text)
    async def send_do(m: Message, state: FSMContext):
        await state.clear()
        users = DBI.q("SELECT user_id FROM users WHERE bot_id=?", cb.id)
        ok = 0
        for u in users:
            try:
                await cb.bot.send_message(u["user_id"], esc(m.text))
                ok += 1
            except TelegramAPIError:
                pass
            await asyncio.sleep(0.05)
        await m.answer(f"Разослано: {ok} из {len(users)}.")

    # кнопки главного меню работают из любого состояния
    @r.message(lambda m: bool(m.text) and any(m.text == it["button"] for it in cb.cfg.get("menu", [])))
    async def menu_button(m: Message, state: FSMContext):
        await state.clear()
        for i, it in enumerate(cfg()["menu"]):
            if it["button"] == m.text:
                return await run(m, it["action"], str(i), state, m.from_user.id)

    @r.callback_query(F.data.startswith("a:"))
    async def sub_action(c: CallbackQuery, state: FSMContext):
        path = c.data[2:]
        act = find_action(cfg(), path)
        await c.answer()
        if act:
            await state.clear()
            await run(c.message, act, path, state, c.from_user.id)

    @r.callback_query(F.data.startswith("qz:"))
    async def quiz_answer(c: CallbackQuery):
        try:
            _, path, qi, oi, score = c.data.split(":")
            qi, oi, score = int(qi), int(oi), int(score)
        except ValueError:
            return await c.answer()
        act = find_action(cfg(), path)
        if not act or act["type"] != "quiz" or qi >= len(act["questions"]):
            return await c.answer("Викторина изменилась, начни заново")
        q = act["questions"][qi]
        ok = oi == q["answer"]
        score += 1 if ok else 0
        verdict = "✅ Верно!" if ok else f"❌ Неверно. Правильно: {esc(q['options'][q['answer']])}"
        explain = f"\n{esc(q['explain'])}" if q.get("explain") else ""
        try:
            await c.message.edit_text(f"{esc(q['q'])}\n\n{verdict}{explain}")
        except TelegramAPIError:
            pass
        await c.answer()
        if qi + 1 < len(act["questions"]):
            await send_question(c.message, act, path, qi + 1, score)
        else:
            total = len(act["questions"])
            mood = "🏆 Отлично!" if score == total else ("👍 Хорошо!" if score >= total / 2 else "💪 Попробуй ещё раз!")
            await c.message.answer(f"Результат: {score} из {total}. {mood}")

    @r.message(HobbyForm.field, F.text)
    async def form_field(m: Message, state: FSMContext):
        data = await state.get_data()
        act = find_action(cfg(), data.get("path", ""))
        if not act or act["type"] != "form":
            return await state.clear()
        answers = data["answers"] + [m.text[:500]]
        i = data["i"] + 1
        if i < len(act["fields"]):
            await state.update_data(i=i, answers=answers)
            return await m.answer(esc(act["fields"][i]))
        await state.clear()
        await m.answer(esc(act["done"]), reply_markup=menu_kb())
        who = m.from_user.full_name + (f" (@{m.from_user.username})" if m.from_user.username else "")
        body = "\n".join(f"<b>{esc(f)}</b>\n{esc(a)}" for f, a in zip(act["fields"], answers))
        await cb.notify_owner(f"📝 Новая анкета от {esc(who)}:\n\n{body}")

    @r.message(HobbyChat.chat, F.text)
    async def chat(m: Message, state: FSMContext):
        path = (await state.get_data()).get("path", "")
        act = find_action(cfg(), path)
        if not act or act["type"] != "ai":
            return await state.clear()
        await ai_reply(m, act["persona"], path)

    @r.message(F.voice)
    async def voice_msg(m: Message, state: FSMContext):
        """Голосовое: в разговоре с персонажем — ему; иначе — ИИ «на свободный текст», если он есть."""
        if not (VOICE and AI_API_KEY):
            return await m.answer("Голосовые я пока не понимаю, напишите текстом 🙂")
        persona, key = None, "fallback"
        if await state.get_state() == HobbyChat.chat.state:
            key = (await state.get_data()).get("path", "")
            act = find_action(cfg(), key)
            persona = act["persona"] if act and act["type"] == "ai" else None
        if persona is None:
            fb = cfg()["fallback"]
            if fb["type"] != "ai":
                return await m.answer("Голосом я умею болтать только в разговоре с персонажем. Выберите кнопку в меню 👇")
            persona, key = fb["persona"], "fallback"
        text = await heard(m)
        if text:
            await ai_reply(m, persona, key, text=text, voice=True)

    @r.message(F.text)
    async def fallback(m: Message, state: FSMContext):
        fb = cfg()["fallback"]
        if fb["type"] == "ai" and AI_API_KEY:
            await ai_reply(m, fb["persona"], "fallback")
        elif fb["type"] == "random":
            await m.answer(esc(random.choice(fb["items"])))
        else:
            await m.answer(esc(fb.get("text") or "Выберите кнопку в меню 👇"), reply_markup=menu_kb())

    return r


async def ai_miniapp(cfg: dict, description: str) -> str:
    context = f"Приложение для Telegram-бота «{cfg.get('business_name', '')}»."
    if not is_hobby(cfg):
        info = {k: cfg[k] for k in ("business_name", "services", "catalog", "address", "phone") if cfg.get(k)}
        context += " Сведения о бизнесе: " + json.dumps(info, ensure_ascii=False)
    return await ai_html(MINIAPP_SYSTEM, [{"role": "user", "content": context + "\n\nЧто должно делать приложение:\n"
                                         + description}], temperature=0.6)


async def ai_html(system: str, messages: list, max_tokens: int = 8000, temperature: float = 0.5) -> str:
    """Запрос HTML-страницы. Если ответ оборвался на лимите длины, просит ИИ продолжить и склеивает куски."""
    text = await ai_request(system, messages, max_tokens=max_tokens, temperature=temperature)
    for _ in range(3):
        t = text.strip()
        if t.startswith("ERROR") or re.search(r"</html>", t, re.I) or not re.search(r"<(!DOCTYPE|html)", t, re.I):
            break
        more = await ai_request(system, messages + [
            {"role": "assistant", "content": text},
            {"role": "user", "content": "Ответ оборвался. Продолжи код ТОЧНО с того места, где остановился, "
                                        "без повторов, без ``` и без пояснений — до </html>."}],
            max_tokens=max_tokens, temperature=0.2)
        text += re.sub(r"^\s*```[a-z]*\s*\n?", "", more)
    try:
        return _extract_html(text)
    except AIError:
        try:
            os.makedirs("apk", exist_ok=True)
            with open(os.path.join("apk", "last_ai_fail.txt"), "w", encoding="utf-8") as f:
                f.write(text[-20000:])
        except OSError:
            pass
        raise


def _extract_html(text: str) -> str:
    t = re.sub(r"```[a-zA-Z]*", "", text).strip()
    if t.startswith("ERROR"):
        raise AIError(t[6:].strip()[:300] or "так сделать нельзя")
    m = re.search(r"<!DOCTYPE html.*?</html>", t, re.S | re.I) or re.search(r"<html.*?</html>", t, re.S | re.I)
    if not m:
        raise AIError("ИИ не вернул страницу. Попробуйте описать иначе.")
    doc = m.group(0)
    if "telegram-web-app.js" not in doc:
        doc = doc.replace("<head>", '<head>\n<script src="https://telegram.org/js/telegram-web-app.js"></script>', 1)
    return doc


async def ai_miniapp_edit(cfg: dict, current_html: str, change: str) -> str:
    """Правит уже готовое мини-приложение по просьбе владельца."""
    prompt = (f"Вот текущее мини-приложение бота «{cfg.get('business_name', '')}»:\n\n{current_html[:60000]}\n\n"
              f"Внеси изменения: {change}\n\nСохрани всё, что работало, и верни ПОЛНЫЙ новый HTML-документ.")
    return await ai_html(MINIAPP_SYSTEM, [{"role": "user", "content": prompt}], temperature=0.4)


# --------------------------------------------------------------- приложения и игры на заказ (APK и ссылка для iPhone)
# Как делается: 1) ИИ продумывает план  2) пишет код по плану  3) невидимый браузер запускает и «нажимает»
# приложение, ловит ошибки  4) ИИ исправляет (до 2 раз)  5) сборка APK или публикация ссылки.

APP_RULES = """Это ОДНА веб-страница, которая открывается во весь экран телефона как отдельное приложение
(не в Telegram и не в браузере).
Верни ТОЛЬКО полный HTML-документ, от <!DOCTYPE html> до </html>, без пояснений и без ```.
Требования:
- всё в одном файле: CSS в <style>, JS в <script>; никаких сетевых запросов, внешних шрифтов, картинок и CDN;
- в <title> — короткое название приложения (до 24 символов), оно станет именем на экране телефона;
- <meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no, viewport-fit=cover">;
- удобно пальцем: крупные кнопки, без горизонтальной прокрутки, отступы под вырез экрана (env(safe-area-inset-*));
- данные пользователя храни в localStorage; интерфейс на русском, если не попросили другой язык;
- дизайн современный: карточки со скруглёнными углами, мягкие тени, градиенты, иконки-эмодзи, плавные анимации,
  нижняя панель вкладок, если разделов несколько; светлая и тёмная тема по prefers-color-scheme;
- если это игра: можно (и для сложных игр нужно) использовать движок Phaser 3 — подключай ровно так:
  <script src="phaser.min.js"></script> (файл уже лежит рядом, другие пути и CDN запрещены). Игра на весь экран
  (scale: {mode: Phaser.Scale.RESIZE} или FIT), графика рисуется кодом (this.add.graphics, фигуры, частицы,
  generateTexture), без загрузки картинок; управление пальцем (тапы, свайпы, экранные кнопки), без клавиатуры;
  экран старта, счёт, рекорд в localStorage, экран проигрыша с кнопкой «Ещё раз», нарастающая сложность;
  звуки — через Web Audio API (сгенерированные). Простую игру можно и без Phaser, на <canvas>;
- код должен запускаться без ошибок: объявляй переменные до использования, не обращайся к несуществующим элементам;
- пиши компактно (до ~600 строк): без длинных комментариев и повторов, общие стили и функции выноси один раз;
- не проси пароли, номера карт и личные данные, никуда ничего не отправляй.
Сделай приложение или игру красивыми, законченными и рабочими — чтобы было интересно пользоваться или играть.
Если просят фишинг, мошенничество, взлом, вредоносное или незаконное, верни одну строку: ERROR: причина."""

APP_SYSTEM = "Ты опытный разработчик мобильных приложений и игр. " + APP_RULES

PLAN_SYSTEM = """Ты продюсер мобильных приложений и игр. По запросу человека составь короткий, но продуманный план
(15–25 строк, без кода): название (до 24 символов); жанр/тип; экраны и что на каждом; главная механика или
функции по шагам; управление пальцем; что делает интересным (прогресс, уровни, награды, рекорды); визуальный
стиль и цвета; звуки; для игры — использовать ли Phaser 3. Учитывай ограничение: одна HTML-страница, без
интернета и без картинок из сети, графика рисуется кодом. Пиши по-русски, пунктами.
Если запрос про фишинг, мошенничество, взлом или незаконное — ответь одной строкой: ERROR: причина."""

ORDER_KINDS = {"apk": "📦 APK для Android", "pwa": "🍏 ссылка для iPhone"}
APK_LOCK = asyncio.Lock()


def apk_enabled() -> bool:
    try:
        import apk_builder
        return apk_builder.available()
    except Exception:
        return False


def pwa_enabled() -> bool:
    return PUBLIC_URL.startswith("https://")


def kind_enabled(kind: str) -> bool:
    return apk_enabled() if kind == "apk" else pwa_enabled()


def kind_price(kind: str) -> int:
    return APK_PRICE_STARS if kind == "apk" else PWA_PRICE_STARS


def _app_name(page: str) -> str:
    m = re.search(r"<title[^>]*>(.*?)</title>", page, re.S | re.I)
    name = html.unescape(m.group(1)).strip() if m else ""
    return re.sub(r"\s+", " ", name)[:30] or "Моё приложение"


async def _progress(msg, text):
    try:
        await msg.edit_text(text)
    except TelegramAPIError:
        pass


async def _check_and_fix(page: str, task: str, msg, rounds: int = 2):
    """Запускает приложение в невидимом браузере; если есть ошибки — просит ИИ исправить. Возвращает (page, check)."""
    import app_check
    result = None
    for i in range(rounds + 1):
        await _progress(msg, "🧪 Запускаю и проверяю, всё ли работает…" if i == 0 else f"🧪 Проверяю исправления ({i})…")
        result = await app_check.check(page)
        if result is None or result.get("ok"):
            return page, result
        if i == rounds:
            break
        problems = list(result["errors"])
        if result.get("blank"):
            problems.append("после загрузки и нажатий экран остаётся пустым — ничего не отображается")
        await _progress(msg, "🔧 Нашёл ошибки, исправляю…")
        prompt = (f"Задача приложения: {task[:1500]}\n\nВот код:\n\n{page[:60000]}\n\n"
                  "При запуске на телефоне найдены проблемы:\n- " + "\n- ".join(problems) +
                  "\n\nИсправь их, ничего не потеряв из функций, и верни ПОЛНЫЙ исправленный HTML-документ.")
        try:
            page = await ai_html(APP_SYSTEM, [{"role": "user", "content": prompt}], temperature=0.2)
        except AIError:
            break
    return page, result


async def generate_app(description: str, msg) -> tuple:
    """План → код → проверка и исправление. Возвращает (html, check)."""
    await _progress(msg, "📝 Продумываю приложение: экраны, механику, стиль…")
    plan = await ai_request(PLAN_SYSTEM, [{"role": "user", "content": description[:3000]}],
                            max_tokens=1500, temperature=0.7)
    if plan.strip().startswith("ERROR"):
        raise AIError(plan.strip()[6:].strip()[:300] or "так сделать нельзя")
    await _progress(msg, "💻 Пишу код по плану — это самая долгая часть, 1–2 минуты…")
    page = await ai_html(APP_SYSTEM, [{"role": "user", "content":
                         f"Запрос человека:\n{description[:3000]}\n\nПлан:\n{plan[:4000]}\n\nСделай по этому плану."}],
                         temperature=0.5)
    return await _check_and_fix(page, description, msg)


async def edit_app(current: str, description: str, change: str, msg) -> tuple:
    await _progress(msg, "✏️ Вношу изменения…")
    page = await ai_html(APP_SYSTEM, [{"role": "user", "content":
                         f"Вот текущее приложение (исходный запрос: {description[:800]}):\n\n{current[:60000]}\n\n"
                         f"Человек просит изменить: {change[:2000]}\n\n"
                         "Внеси изменения, сохрани всё, что работало, и верни ПОЛНЫЙ HTML-документ."}],
                         temperature=0.4)
    return await _check_and_fix(page, description + "\nИзменение: " + change, msg)


def pwa_url(slug: str) -> str:
    return f"{PUBLIC_URL}/p/{slug}"


def order_markup(o) -> InlineKeyboardMarkup:
    rows = []
    left = FREE_EDITS - (o["edits"] or 0)
    if left > 0:
        rows.append([InlineKeyboardButton(text=f"✏️ Доработать словами (бесплатно: {left})",
                                          callback_data=f"ofix:{o['id']}")])
    other = "pwa" if o["kind"] == "apk" else "apk"
    if kind_enabled(other):
        price = kind_price(other)
        rows.append([InlineKeyboardButton(
            text=f"{ORDER_KINDS[other]} — {price} ⭐️" if price else ORDER_KINDS[other],
            callback_data=f"oadd:{o['id']}:{other}")])
    return InlineKeyboardMarkup(inline_keyboard=rows) if rows else None


async def deliver(o, page: str, check, chat_id: int):
    """Собирает APK или публикует ссылку и отправляет человеку."""
    name = _app_name(page)
    shot = check.get("screenshot") if check else None
    if o["kind"] == "apk":
        import apk_builder
        async with APK_LOCK:
            data, pkg = await asyncio.to_thread(apk_builder.build_apk, page, name, o["pkg"])
        DBI.x("UPDATE apk_orders SET html=?, name=?, pkg=?, status='done' WHERE id=?", page, name, pkg, o["id"])
        o = DBI.q("SELECT * FROM apk_orders WHERE id=?", o["id"])[0]
        if shot:
            await FACTORY_BOT.send_photo(chat_id, BufferedInputFile(shot, "preview.png"), caption=f"Так выглядит «{esc(name)}» 👇")
        fname = re.sub(r"[^\w\- ]", "", name).strip().replace(" ", "_") or "app"
        await FACTORY_BOT.send_document(
            chat_id, BufferedInputFile(data, filename=f"{fname}.apk"),
            caption=f"📦 «{esc(name)}» для Android\n\nКак установить: откройте файл → разрешите установку из этого "
                    "источника → «Установить». Телефон может предупредить, что приложение не из Google Play — это "
                    "нормально. Новая версия после доработки ставится поверх, данные сохраняются.",
            reply_markup=order_markup(o))
    else:
        slug = o["slug"] or secrets.token_urlsafe(9)
        DBI.x("UPDATE apk_orders SET html=?, name=?, slug=?, status='done' WHERE id=?", page, name, slug, o["id"])
        o = DBI.q("SELECT * FROM apk_orders WHERE id=?", o["id"])[0]
        text = (f"🍏 «{esc(name)}» для iPhone готово:\n{pwa_url(slug)}\n\n"
                "Как поставить на экран «Домой»:\n1. Откройте ссылку в <b>Safari</b>.\n"
                "2. Нажмите «Поделиться» (квадрат со стрелкой).\n3. «На экран „Домой“» → «Добавить».\n\n"
                "Появится иконка, приложение откроется во весь экран. Работает и на Android (Chrome → «Добавить на "
                "главный экран»). После доработки ссылка остаётся той же.")
        if shot:
            await FACTORY_BOT.send_photo(chat_id, BufferedInputFile(shot, "preview.png"), caption=text,
                                         reply_markup=order_markup(o))
        else:
            await FACTORY_BOT.send_message(chat_id, text, reply_markup=order_markup(o), disable_web_page_preview=True)
    return name


async def order_fulfil(order_id: int, user_id: int, charge_id: str = None, change: str = None):
    """Выполняет оплаченный заказ (или доработку). При ошибке оплаченного заказа возвращает звёзды."""
    rows = DBI.q("SELECT * FROM apk_orders WHERE id=?", order_id)
    if not rows:
        return
    o = rows[0]
    if not change:
        DBI.x("UPDATE apk_orders SET status='building' WHERE id=?", order_id)
    msg = await FACTORY_BOT.send_message(user_id, "⏳ Начинаю…")
    try:
        if change:
            page, check = await edit_app(o["html"], o["description"], change, msg)
        elif o["source_id"]:
            src = DBI.q("SELECT html FROM apk_orders WHERE id=?", o["source_id"])
            page, check = src[0]["html"], None
            import app_check
            check = await app_check.check(page)
        else:
            page, check = await generate_app(o["description"], msg)
        await _progress(msg, "📦 Собираю приложение…" if o["kind"] == "apk" else "🌐 Публикую приложение…")
        name = await deliver(o, page, check, user_id)
    except Exception as e:
        log.exception("app order %s", order_id)
        why = esc(e) if isinstance(e, AIError) else "ошибка при создании"
        if change:
            return await _progress(msg, f"😔 Не получилось внести изменения: {why}. Попробуйте сформулировать иначе — "
                                        "попытка не засчитана.")
        refunded = False
        if charge_id:
            try:
                await FACTORY_BOT.refund_star_payment(user_id=user_id, telegram_payment_charge_id=charge_id)
                refunded = True
            except TelegramAPIError as err:
                log.warning("refund failed: %s", err)
        DBI.x("UPDATE apk_orders SET status=? WHERE id=?", "refunded" if refunded else "failed", order_id)
        await _progress(msg, f"😔 Не получилось сделать приложение: {why}."
                             + (" Звёзды возвращены." if refunded else
                                (" Напишите /paysupport — вернём звёзды." if charge_id else "")))
        return await notify_admin(f"⚠️ Заказ №{order_id} не выполнен ({esc(type(e).__name__)})"
                                  + (", возврат сделан" if refunded else ""))
    if change:
        DBI.x("UPDATE apk_orders SET edits=edits+1 WHERE id=?", order_id)
    try:
        await msg.delete()
    except TelegramAPIError:
        pass
    await notify_admin(f"{'✏️' if change else '✅'} Заказ №{order_id} ({ORDER_KINDS[o['kind']]}) «{esc(name)}» "
                       + ("доработан" if change else "выполнен"))


def pwa_head(slug: str, name: str) -> str:
    n = html.escape(name)
    return (f'<link rel="manifest" href="/p/{slug}/manifest.json">'
            f'<link rel="apple-touch-icon" href="/p/{slug}/icon.png">'
            f'<meta name="apple-mobile-web-app-capable" content="yes">'
            f'<meta name="mobile-web-app-capable" content="yes">'
            f'<meta name="apple-mobile-web-app-status-bar-style" content="black-translucent">'
            f'<meta name="apple-mobile-web-app-title" content="{n}">')


PWA_CSP = ("default-src 'none'; script-src 'self' 'unsafe-inline'; style-src 'unsafe-inline'; "
           "img-src 'self' data: blob:; font-src data:; media-src data: blob:; connect-src 'self' data: blob:; "
           "manifest-src 'self'; worker-src blob:; form-action 'none'; frame-ancestors 'none'; base-uri 'none'")


# --------------------------------------------------------------- хостинг мини-приложений
# Если в settings.txt указан PUBLIC_URL (https-адрес сервера), фабрика сама раздаёт приложения по адресу
# PUBLIC_URL/a/<код>. Страницам запрещено отправлять данные куда-либо (Content-Security-Policy).

APP_CSP = ("default-src 'none'; script-src 'unsafe-inline' https://telegram.org; style-src 'unsafe-inline'; "
           "img-src data: blob: https:; font-src data:; media-src data: blob: https:; connect-src 'none'; "
           "form-action 'none'; frame-ancestors https://web.telegram.org https://*.telegram.org; base-uri 'none'")


def publish_webapp(bot_id: int, html_doc: str, description: str) -> str:
    row = DBI.q("SELECT slug FROM webapps WHERE bot_id=?", bot_id)
    slug = row[0]["slug"] if row else secrets.token_urlsafe(9)
    DBI.x("INSERT INTO webapps(slug, bot_id, html, description, updated) VALUES(?,?,?,?,?) "
          "ON CONFLICT(slug) DO UPDATE SET html=excluded.html, description=excluded.description, updated=excluded.updated",
          slug, bot_id, html_doc, description[:3000], local_now().isoformat(sep=" ")[:16])
    return f"{PUBLIC_URL}/a/{slug}?v={int(datetime.now().timestamp())}"


async def start_web():
    from aiohttp import web

    async def app_page(req):
        row = DBI.q("SELECT html, bot_id FROM webapps WHERE slug=?", req.match_info["slug"])
        if not row or is_suspended(row[0]["bot_id"]):
            return web.Response(status=404, text="Приложение не найдено или бот приостановлен.",
                                content_type="text/plain", charset="utf-8")
        return web.Response(text=row[0]["html"], content_type="text/html", charset="utf-8", headers={
            "Content-Security-Policy": APP_CSP, "X-Content-Type-Options": "nosniff",
            "Referrer-Policy": "no-referrer", "Cache-Control": "no-cache"})

    async def health(_req):
        return web.Response(text="ok")

    def _pwa_row(slug):
        row = DBI.q("SELECT * FROM apk_orders WHERE slug=? AND kind='pwa' AND status='done'", slug)
        return row[0] if row else None

    async def pwa_page(req):
        o = _pwa_row(req.match_info["slug"])
        if not o:
            return web.Response(status=404, text="Приложение не найдено.", content_type="text/plain", charset="utf-8")
        import apk_builder
        page = apk_builder.prepare_html(o["html"])
        head = pwa_head(o["slug"], o["name"] or "Приложение")
        page = re.sub(r"(<head[^>]*>)", lambda mm: mm.group(1) + head, page, count=1, flags=re.I) \
            if re.search(r"<head[^>]*>", page, re.I) else head + page
        return web.Response(text=page, content_type="text/html", charset="utf-8", headers={
            "Content-Security-Policy": PWA_CSP, "X-Content-Type-Options": "nosniff",
            "Referrer-Policy": "no-referrer", "Cache-Control": "no-cache"})

    async def pwa_manifest(req):
        o = _pwa_row(req.match_info["slug"])
        if not o:
            raise web.HTTPNotFound()
        slug = o["slug"]
        return web.json_response({
            "name": o["name"] or "Приложение", "short_name": (o["name"] or "Приложение")[:12],
            "start_url": f"/p/{slug}", "scope": f"/p/{slug}", "display": "standalone",
            "background_color": "#0a0a14", "theme_color": "#0a0a14",
            "icons": [{"src": f"/p/{slug}/icon.png", "sizes": "512x512", "type": "image/png"}]},
            content_type="application/manifest+json")

    async def pwa_icon(req):
        o = _pwa_row(req.match_info["slug"])
        if not o:
            raise web.HTTPNotFound()
        import apk_builder
        path = os.path.join(apk_builder.WORK, f"icon-{o['slug']}.png")
        if not os.path.exists(path):
            os.makedirs(apk_builder.WORK, exist_ok=True)
            await asyncio.to_thread(apk_builder._icon_png, o["name"] or "A", path, 512)
        return web.FileResponse(path, headers={"Cache-Control": "public, max-age=86400"})

    async def lib_file(req):
        name = req.match_info["name"]
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "libs", name)
        if not re.fullmatch(r"[\w.\-]+\.js", name) or not os.path.isfile(path):
            raise web.HTTPNotFound()
        return web.FileResponse(path, headers={"Cache-Control": "public, max-age=604800",
                                               "Content-Type": "application/javascript"})

    app = web.Application(client_max_size=64 * 1024)
    async def api_seen(req):
        cors = {"Access-Control-Allow-Origin": "*", "Access-Control-Allow-Methods": "POST, OPTIONS",
                "Access-Control-Allow-Headers": "Content-Type"}
        if req.method == "OPTIONS":
            return web.Response(headers=cors)
        try:
            body = await req.json()
        except Exception:
            return web.Response(status=400, headers=cors)
        u = check_init_data(str(body.get("initData") or ""), FACTORY_TOKEN)
        if not u:
            return web.Response(status=403, headers=cors)
        from aiogram.types import User
        try:
            await seen_user(User(id=u["id"], is_bot=False, first_name=u.get("first_name") or "",
                                 last_name=u.get("last_name"), username=u.get("username"),
                                 language_code=u.get("language_code"), is_premium=u.get("is_premium")),
                            str(body.get("platform") or "unknown"))
        except Exception:
            log.exception("api seen")
        return web.json_response({"ok": True}, headers=cors)

    app.router.add_route("*", "/api/seen", api_seen)
    app.router.add_get("/a/{slug}", app_page)
    app.router.add_get("/p/{name:[\\w.\\-]+\\.js}", lib_file)
    app.router.add_get("/p/{slug}", pwa_page)
    app.router.add_get("/p/{slug}/manifest.json", pwa_manifest)
    app.router.add_get("/p/{slug}/icon.png", pwa_icon)
    app.router.add_get("/health", health)
    runner = web.AppRunner(app, access_log=None)
    await runner.setup()
    await web.TCPSite(runner, "127.0.0.1", WEB_PORT).start()
    log.info("mini-app hosting on %s (local port %d)", PUBLIC_URL, WEB_PORT)


# --------------------------------------------------------------- factory bot

class Create(StatesGroup):
    desc = State()
    confirm = State()
    change = State()
    token = State()


class Edit(StatesGroup):
    change = State()


class AppOrder(StatesGroup):
    desc = State()


class AppFix(StatesGroup):
    text = State()


class PaySupport(StatesGroup):
    text = State()


class MiniApp(StatesGroup):
    desc = State()
    url = State()


EXAMPLE = ("Например: <i>«Барбершоп „Борода“ на Ленина 5. Стрижка 1500 ₽ 45 минут, борода 800 ₽ 30 минут, "
           "стрижка + борода 2000 ₽. Работаем с 10 до 21, в воскресенье до 18. Телефон +7 900 000-00-00»</i>\n\n"
           "или <i>«Пиццерия с доставкой, 6 видов пиццы от 450 ₽, доставка по городу бесплатно от 1000 ₽»</i>.")


def factory_router() -> Router:
    r = Router()
    main_kb = ikb([[("🏪 Бот для бизнеса", "new")], [("🎨 Любительский бот", "newh")],
                   [("📦 Приложение или игра для Android", "order:apk")],
                   [("🍏 Приложение или игра для iPhone", "order:pwa")], [("🤖 Мои боты", "list")]])

    @r.message(CommandStart())
    async def start(m: Message, state: FSMContext):
        await state.clear()
        await m.answer("Привет! Я делаю Telegram-ботов за пару минут.\n\n"
                       "🏪 <b>Бот для бизнеса</b> — запись клиентов, каталог и заказы, ответы на вопросы, "
                       "напоминания, ИИ-консультант.\n"
                       "🎨 <b>Любительский бот</b> — любой бот для себя и друзей: викторины, предсказания, "
                       "анкеты, ИИ-персонажи, разделы с кнопками.\n\n"
                       "📱 <b>Приложения и игры</b> для Android и iPhone — по вашему описанию, ИИ сам "
                       "продумает, напишет и проверит.\n\n"
                       "А к любому боту можно добавить мини-приложение.", reply_markup=main_kb)
        if FACTORY_WEBAPP_URL.startswith("https://"):
            kb = ReplyKeyboardMarkup(keyboard=[[KeyboardButton(text="📱 Открыть фабрику",
                                                                web_app=WebAppInfo(url=factory_webapp_url()))]],
                                     resize_keyboard=True)
            await m.answer("Или соберите бота в удобном приложении: шаблоны, конструктор, черновики 👇", reply_markup=kb)

    @r.message(Command("cancel"))
    async def cancel(m: Message, state: FSMContext):
        await state.clear()
        await m.answer("Отменено.", reply_markup=main_kb)

    async def ask_desc(m: Message, uid: int, state: FSMContext, kind: str = "business"):
        if len(DBI.bots_of(uid)) >= MAX_BOTS_PER_USER:
            return await m.answer(f"Можно создать не больше {MAX_BOTS_PER_USER} ботов.")
        await state.set_state(Create.desc)
        await state.update_data(kind=kind)
        if kind == "hobby":
            return await m.answer(
                "Опишите любого бота, какого хотите. Например:\n"
                "<i>«Бот-пират: рассказывает морские байки, даёт пиратские предсказания, проводит викторину "
                "про моря и болтает в образе капитана»</i>\n"
                "<i>«Бот для нашего класса: расписание звонков, викторина по истории, анкета "
                "„кто что хочет на Новый год“ и генератор шуток»</i>\n"
                "<i>«Тренер по английскому: слово дня, тест на 10 вопросов и разговорный партнёр»</i>")
        await m.answer("Опишите бизнес и что должен уметь бот: услуги или товары, цены, часы работы, "
                       "адрес, телефон, частые вопросы клиентов.\n\n" + EXAMPLE)

    @r.message(F.web_app_data)
    async def from_webapp(m: Message, state: FSMContext):
        """Описание, собранное в мини-приложении фабрики."""
        try:
            data = json.loads(m.web_app_data.data)
            kind = "hobby" if data.get("kind") == "hobby" else "business"
            desc = str(data.get("description") or "").strip()[:4000]
            if data.get("platform"):
                await seen_user(m.from_user, str(data["platform"]))
        except (ValueError, AttributeError):
            return await m.answer("Не смог прочитать данные из приложения, попробуйте ещё раз.")
        if len(desc) < 10:
            return await m.answer("Описание пустое, допишите его в приложении.")
        if len(DBI.bots_of(m.from_user.id)) >= MAX_BOTS_PER_USER:
            return await m.answer(f"Можно создать не больше {MAX_BOTS_PER_USER} ботов.")
        await state.clear()
        await state.update_data(kind=kind)
        await m.answer("📨 Получил описание из приложения:\n\n<i>" + esc(desc[:1500]) + "</i>")
        cfg = await run_ai(m, ai_create_hobby(desc) if kind == "hobby" else ai_create(desc))
        if cfg:
            await show_preview(m, state, cfg)

    @r.message(Command("new"))
    async def new_cmd(m: Message, state: FSMContext):
        await ask_desc(m, m.from_user.id, state)

    @r.callback_query(F.data == "new")
    async def new_cb(c: CallbackQuery, state: FSMContext):
        await ask_desc(c.message, c.from_user.id, state)
        await c.answer()

    @r.callback_query(F.data == "newh")
    async def newh_cb(c: CallbackQuery, state: FSMContext):
        await ask_desc(c.message, c.from_user.id, state, "hobby")
        await c.answer()

    async def run_ai(m: Message, coro):
        wait = await m.answer("⏳ ИИ собирает бота…")
        try:
            cfg = await coro
        except AIError as e:
            await wait.edit_text(f"Не получилось: {esc(e)}")
            return None
        except Exception as e:
            log.exception("ai")
            await wait.edit_text(f"Ошибка ИИ: {esc(type(e).__name__)}. Попробуйте ещё раз.")
            return None
        await wait.delete()
        return cfg

    async def show_preview(m: Message, state: FSMContext, cfg: dict):
        await state.update_data(cfg=cfg)
        await state.set_state(Create.confirm)
        await m.answer(summary_any(cfg) + "\n\nВсё верно?",
                       reply_markup=ikb([[("✅ Да, дальше", "c_ok")], [("✏️ Изменить", "c_edit")],
                                         [("✖️ Отмена", "c_cancel")]]))

    @r.message(Create.desc, F.text)
    async def got_desc(m: Message, state: FSMContext):
        kind = (await state.get_data()).get("kind", "business")
        cfg = await run_ai(m, ai_create_hobby(m.text[:4000]) if kind == "hobby" else ai_create(m.text[:4000]))
        if cfg:
            await show_preview(m, state, cfg)

    @r.callback_query(Create.confirm, F.data == "c_edit")
    async def c_edit(c: CallbackQuery, state: FSMContext):
        await state.set_state(Create.change)
        await c.message.answer("Что изменить? Например: «добавь услугу детская стрижка 1000 ₽» или «в субботу выходной».")
        await c.answer()

    @r.message(Create.change, F.text)
    async def c_change(m: Message, state: FSMContext):
        cfg = (await state.get_data())["cfg"]
        new = await run_ai(m, ai_edit_any(cfg, m.text[:2000]))
        await show_preview(m, state, new or cfg)

    @r.callback_query(Create.confirm, F.data == "c_cancel")
    async def c_cancel(c: CallbackQuery, state: FSMContext):
        await state.clear()
        await c.message.answer("Отменено.", reply_markup=main_kb)
        await c.answer()

    @r.callback_query(Create.confirm, F.data == "c_ok")
    async def c_ok(c: CallbackQuery, state: FSMContext):
        await state.set_state(Create.token)
        await c.message.answer(
            "Теперь нужен ключ (токен) нового бота:\n"
            "1. Откройте @BotFather и отправьте /newbot\n"
            "2. Придумайте имя и адрес бота (должен заканчиваться на bot)\n"
            "3. Скопируйте токен вида <code>123456789:AAH...</code> и пришлите сюда.")
        await c.answer()

    @r.message(Create.token, F.text)
    async def got_token(m: Message, state: FSMContext):
        token = m.text.strip()
        try:
            await m.delete()  # токен — секрет, не оставляем его в переписке
        except TelegramAPIError:
            pass
        try:
            validate_token(token)
        except TokenValidationError:
            return await m.answer("Это не похоже на токен. Скопируйте его из @BotFather целиком.")
        if token == FACTORY_TOKEN or DBI.q("SELECT id FROM bots WHERE token=?", token):
            return await m.answer("Этот бот уже подключён. Создайте в @BotFather нового бота.")
        probe = Bot(token)
        try:
            me = await probe.get_me()
        except TelegramAPIError:
            return await m.answer("Telegram не принял этот токен. Проверьте его в @BotFather.")
        finally:
            await probe.session.close()
        cfg = (await state.get_data())["cfg"]
        uid = m.from_user.id
        tr = DBI.q("SELECT used FROM trials WHERE owner_id=?", uid)
        used = tr[0]["used"] if tr else 0
        has_trial = (not billing_on()) or is_free_owner(uid) or used < FREE_TRIAL_BOTS
        start_until = local_now() + timedelta(days=TRIAL_DAYS if has_trial else 0)
        bid = DBI.x("INSERT INTO bots(owner_id, token, username, config, created, paid_until, suspended) "
                    "VALUES(?,?,?,?,?,?,?)",
                    uid, token, me.username, json.dumps(cfg, ensure_ascii=False),
                    local_now().isoformat(sep=" ")[:16], start_until.isoformat(sep=" ")[:16],
                    0 if has_trial else 1)
        DBI.x("INSERT INTO trials(owner_id, used) VALUES(?, 1) ON CONFLICT(owner_id) DO UPDATE SET used=used+1", uid)
        cb = ChildBot(DBI.bot(bid))
        await cb.start()
        RUNNING[bid] = cb
        await state.clear()
        trial = ""
        if billing_on() and not is_free_owner(uid):
            if has_trial:
                trial = (f"\n\n🎁 Первые {TRIAL_DAYS} дней — бесплатно. Потом {PRICE_STARS} ⭐️ за 30 дней, "
                         "я заранее напомню.")
            else:
                trial = (f"\n\n💳 Бесплатный месяц действует для первых {FREE_TRIAL_BOTS} ботов. Этот бот "
                         f"заработает после оплаты: {PRICE_STARS} ⭐️ за 30 дней.")
        head = "🎉 Готово! Ваш бот работает" if has_trial or not billing_on() else "🎉 Бот создан"
        await m.answer(f"{head}: @{esc(me.username)}\nhttps://t.me/{esc(me.username)}\n\n"
                       "Откройте его и нажмите /start, чтобы проверить. Уведомления (записи, заказы, анкеты) "
                       "будут приходить сюда. Мини-приложение можно добавить в «Мои боты»." + trial,
                       reply_markup=main_kb)
        if billing_on() and not has_trial:
            await m.answer("Оплатить и запустить бота:", reply_markup=await pay_markup(DBI.bot(bid)))
        await notify_admin(f"🆕 Новый бот @{esc(me.username)} от {esc(m.from_user.full_name)} (id {m.from_user.id})"
                           + ("" if has_trial else " — без бесплатного месяца"))

    @r.callback_query(F.data == "list")
    async def my_bots(c: CallbackQuery):
        bots = DBI.bots_of(c.from_user.id)
        if not bots:
            await c.message.answer("У вас пока нет ботов.", reply_markup=main_kb)
            return await c.answer()
        for b in bots:
            status = "работает" if b["active"] else "выключен"
            sub = f"\nПодписка: {sub_status(b)}" if billing_on() else ""
            await c.message.answer(
                f"@{esc(b['username'])} — {status}{sub}",
                reply_markup=ikb([[("✏️ Изменить", f"edit:{b['id']}"), ("📋 Настройки", f"show:{b['id']}")],
                                  [("📱 Мини-приложение", f"app:{b['id']}")] +
                                  ([("💳 Подписка", f"pay:{b['id']}")] if billing_on() else []),
                                  [("⏸ Выключить" if b["active"] else "▶️ Включить", f"toggle:{b['id']}"),
                                   ("🗑 Удалить", f"del:{b['id']}")]]))
        await c.answer()

    def own(c: CallbackQuery):
        b = DBI.bot(int(c.data.split(":")[1]))
        return b if b and b["owner_id"] == c.from_user.id else None

    @r.callback_query(F.data.startswith("show:"))
    async def show(c: CallbackQuery):
        b = own(c)
        if b:
            await c.message.answer(summary_any(json.loads(b["config"])))
        await c.answer()

    @r.callback_query(F.data.startswith("edit:"))
    async def edit(c: CallbackQuery, state: FSMContext):
        b = own(c)
        if not b:
            return await c.answer()
        await state.set_state(Edit.change)
        await state.update_data(bot_id=b["id"])
        await c.message.answer(f"Что изменить в @{esc(b['username'])}? Напишите своими словами.")
        await c.answer()

    @r.message(Edit.change, F.text)
    async def edit_do(m: Message, state: FSMContext):
        bid = (await state.get_data())["bot_id"]
        b = DBI.bot(bid)
        if not b or b["owner_id"] != m.from_user.id:
            return await state.clear()
        new = await run_ai(m, ai_edit_any(json.loads(b["config"]), m.text[:2000]))
        await state.clear()
        if not new:
            return
        DBI.x("UPDATE bots SET config=? WHERE id=?", json.dumps(new, ensure_ascii=False), bid)
        if bid in RUNNING:
            RUNNING[bid].cfg = new
        await m.answer("✅ Изменения уже работают.\n\n" + summary_any(new) +
                       "\n\nКлиентам, у которых бот уже открыт, новое меню появится после /start.",
                       reply_markup=main_kb)

    @r.callback_query(F.data.startswith("toggle:"))
    async def toggle(c: CallbackQuery):
        b = own(c)
        if not b:
            return await c.answer()
        if b["active"]:
            DBI.x("UPDATE bots SET active=0 WHERE id=?", b["id"])
            cb = RUNNING.pop(b["id"], None)
            if cb:
                await cb.stop()
            await c.message.edit_text(f"@{esc(b['username'])} выключен.")
        else:
            DBI.x("UPDATE bots SET active=1 WHERE id=?", b["id"])
            cb = ChildBot(DBI.bot(b["id"]))
            await cb.start()
            RUNNING[b["id"]] = cb
            await c.message.edit_text(f"@{esc(b['username'])} снова работает.")
        await c.answer()

    @r.callback_query(F.data.startswith("del:"))
    async def delete(c: CallbackQuery):
        b = own(c)
        if not b:
            return await c.answer()
        await c.message.edit_text(f"Удалить @{esc(b['username'])} вместе с записями и заказами? Это нельзя отменить.",
                                  reply_markup=ikb([[("Да, удалить", f"del2:{b['id']}"), ("Нет", "list")]]))
        await c.answer()

    @r.callback_query(F.data.startswith("del2:"))
    async def delete2(c: CallbackQuery):
        b = own(c)
        if not b:
            return await c.answer()
        cb = RUNNING.pop(b["id"], None)
        if cb:
            await cb.stop()
        for t in ("bookings", "orders", "users"):
            DBI.x(f"DELETE FROM {t} WHERE bot_id=?", b["id"])
        DBI.x("DELETE FROM bots WHERE id=?", b["id"])
        await c.message.edit_text(f"@{esc(b['username'])} удалён.")
        await c.answer()

    # ---- приложения и игры на заказ: APK для Android и ссылка для iPhone (разовая оплата)
    async def order_intro(m: Message, uid: int, kind: str, state: FSMContext):
        if not kind_enabled(kind):
            return await m.answer(("📦 Сборка Android-приложений" if kind == "apk" else "🍏 Приложения для iPhone")
                                  + " скоро заработают. Загляните чуть позже 🙏")
        await state.set_state(AppOrder.desc)
        await state.update_data(kind=kind)
        price = "" if is_free_owner(uid) or not kind_price(kind) else \
            f"\n\nСтоимость: {kind_price(kind)} ⭐️ за одно приложение, {FREE_EDITS} доработки словами — бесплатно."
        what = "готовый файл .apk для установки на Android" if kind == "apk" else \
            "ссылку — приложение ставится на экран «Домой» iPhone и открывается во весь экран"
        await m.answer(
            f"{ORDER_KINDS[kind].split(' ', 1)[0]} <b>Приложение или игра по вашему описанию</b>\n\n"
            "Опишите что угодно: что в нём должно быть и как оно выглядит. Например:\n"
            "<i>«Трекер воды: цель на день, кнопки +250 мл, история за неделю, тёмная тема»</i>\n"
            "<i>«Меню кофейни „Зерно“ с ценами, корзиной и кнопкой позвонить»</i>\n"
            "<i>«Гонки: машинка уворачивается от препятствий, монеты, ускорение, рекорды»</i>\n\n"
            f"ИИ продумает план, напишет код, сам проверит, что всё работает, и пришлёт {what}." + price +
            "\n\nОтмена — /cancel")

    @r.callback_query(F.data.in_({"apk", "order:apk", "order:pwa"}))
    async def order_start(c: CallbackQuery, state: FSMContext):
        await order_intro(c.message, c.from_user.id, "pwa" if c.data == "order:pwa" else "apk", state)
        await c.answer()

    async def order_checkout(m: Message, uid: int, oid: int, kind: str, text: str):
        price = kind_price(kind)
        if is_free_owner(uid) or price <= 0:
            DBI.x("UPDATE apk_orders SET status='paid' WHERE id=?", oid)
            asyncio.create_task(order_fulfil(oid, uid))
            return
        url = await FACTORY_BOT.create_invoice_link(
            title="Приложение для Android" if kind == "apk" else "Приложение для iPhone",
            description=(text or "Приложение по описанию")[:250], payload=f"ord:{oid}", currency="XTR",
            prices=[LabeledPrice(label="Приложение", amount=price)])
        await m.answer("Принято! После оплаты ИИ сразу начнёт работу. Если сделать не получится, "
                       "звёзды вернутся автоматически.",
                       reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
                           text=f"⭐️ Оплатить {price} звёзд", url=url)]]))

    @r.message(AppOrder.desc, F.text)
    async def order_desc(m: Message, state: FSMContext):
        text = m.text.strip()
        if len(text) < 15:
            return await m.answer("Опишите чуть подробнее: что в приложении будет и для чего оно.")
        kind = (await state.get_data()).get("kind", "apk")
        await state.clear()
        oid = DBI.x("INSERT INTO apk_orders(owner_id, description, kind, created) VALUES(?,?,?,?)",
                    m.from_user.id, text[:3000], kind, local_now().isoformat(sep=" ")[:16])
        await order_checkout(m, m.from_user.id, oid, kind, "По описанию: " + text)

    def own_order(c: CallbackQuery):
        try:
            rows = DBI.q("SELECT * FROM apk_orders WHERE id=?", int(c.data.split(":")[1]))
        except ValueError:
            return None
        return rows[0] if rows and rows[0]["owner_id"] == c.from_user.id and rows[0]["status"] == "done" else None

    @r.callback_query(F.data.startswith("ofix:"))
    async def order_fix(c: CallbackQuery, state: FSMContext):
        o = own_order(c)
        if not o:
            return await c.answer("Заказ не найден", show_alert=True)
        if (o["edits"] or 0) >= FREE_EDITS:
            return await c.answer("Бесплатные доработки закончились — закажите новое приложение.", show_alert=True)
        await state.set_state(AppFix.text)
        await state.update_data(order_id=o["id"])
        await c.message.answer(f"Что изменить в «{esc(o['name'])}»? Напишите обычными словами, например: "
                               "<i>«сделай сложнее и добавь уровни», «поменяй цвета на зелёные», «добавь раздел "
                               "с акциями»</i>. /cancel — отмена.")
        await c.answer()

    @r.message(AppFix.text, F.text)
    async def order_fix_text(m: Message, state: FSMContext):
        oid = (await state.get_data()).get("order_id")
        await state.clear()
        rows = DBI.q("SELECT * FROM apk_orders WHERE id=?", oid)
        if not rows or rows[0]["owner_id"] != m.from_user.id or (rows[0]["edits"] or 0) >= FREE_EDITS:
            return
        asyncio.create_task(order_fulfil(oid, m.from_user.id, change=m.text.strip()))

    @r.callback_query(F.data.startswith("oadd:"))
    async def order_add(c: CallbackQuery):
        o = own_order(c)
        kind = c.data.split(":")[2] if c.data.count(":") == 2 else ""
        if not o or kind not in ORDER_KINDS or not kind_enabled(kind):
            return await c.answer("Сейчас недоступно", show_alert=True)
        oid = DBI.x("INSERT INTO apk_orders(owner_id, description, kind, source_id, created) VALUES(?,?,?,?,?)",
                    c.from_user.id, o["description"], kind, o["id"], local_now().isoformat(sep=" ")[:16])
        await order_checkout(c.message, c.from_user.id, oid, kind,
                             f"«{o['name']}» — " + ("APK для Android" if kind == "apk" else "ссылка для iPhone"))
        await c.answer()

    # ---- оплата звёздами
    @r.callback_query(F.data.startswith("pay:"))
    async def pay(c: CallbackQuery):
        b = own(c)
        if not b:
            return await c.answer()
        if is_free_owner(b["owner_id"]):
            await c.message.answer("Это ваш бот — для вас он бесплатный ♾")
            return await c.answer()
        await c.message.answer(
            f"Бот @{esc(b['username'])}\nПодписка: {sub_status(b)}\n\n"
            f"Стоимость: {PRICE_STARS} ⭐️ за 30 дней. Подписка продлевается сама каждый месяц, "
            "отменить можно в любой момент: Настройки Telegram → Мои звёзды → подписки. "
            "Если оплатить раньше срока, новые 30 дней добавятся к оставшимся.\n\n"
            "Вопросы по оплате: /paysupport",
            reply_markup=await pay_markup(b))
        await c.answer()

    @r.pre_checkout_query()
    async def pre_checkout(q: PreCheckoutQuery):
        ok = False
        try:
            kind, bid = q.invoice_payload.split(":")
            if kind == "ord":
                o = DBI.q("SELECT status FROM apk_orders WHERE id=?", int(bid))
                ok = bool(o) and o[0]["status"] == "new" and q.currency == "XTR"
            else:
                ok = kind == "bot" and DBI.bot(int(bid)) is not None and q.currency == "XTR"
        except Exception:
            pass
        await q.answer(ok=ok, error_message=None if ok else "Этот бот уже удалён. Оплата не списана.")

    @r.message(F.successful_payment)
    async def paid(m: Message):
        sp = m.successful_payment
        if sp.invoice_payload.startswith("ord:"):
            oid = int(sp.invoice_payload.split(":")[1])
            DBI.x("UPDATE apk_orders SET status='paid', charge_id=?, stars=? WHERE id=?",
                  sp.telegram_payment_charge_id, sp.total_amount, oid)
            DBI.x("INSERT INTO payments(bot_id, owner_id, stars, charge_id, recurring, paid_until, created) "
                  "VALUES(0,?,?,?,0,'',?)", m.from_user.id, sp.total_amount, sp.telegram_payment_charge_id,
                  local_now().isoformat(sep=" ")[:16])
            await notify_admin(f"💰 Оплата {sp.total_amount} ⭐️ за приложение от {esc(m.from_user.full_name)}")
            asyncio.create_task(order_fulfil(oid, m.from_user.id, sp.telegram_payment_charge_id))
            return
        try:
            bid = int(sp.invoice_payload.split(":")[1])
        except Exception:
            return
        b = DBI.bot(bid)
        if not b:
            return
        now = local_now()
        base = max(paid_until(b), now)
        until = base + timedelta(days=30)  # оплата раньше срока не сгорает: 30 дней добавляются к остатку
        DBI.x("UPDATE bots SET paid_until=?, suspended=0, warned=0 WHERE id=?", until.isoformat(sep=" ")[:16], bid)
        DBI.x("INSERT INTO payments(bot_id, owner_id, stars, charge_id, recurring, paid_until, created) "
              "VALUES(?,?,?,?,?,?,?)", bid, m.from_user.id, sp.total_amount, sp.telegram_payment_charge_id,
              1 if sp.is_recurring and not sp.is_first_recurring else 0, until.isoformat(sep=" ")[:16],
              now.isoformat(sep=" ")[:16])
        if b["active"] and bid not in RUNNING:
            cb = ChildBot(DBI.bot(bid))
            await cb.start()
            RUNNING[bid] = cb
        await m.answer(f"✅ Спасибо! @{esc(b['username'])} оплачен до {until:%d.%m.%Y}. Бот работает.")
        await notify_admin(f"💰 Оплата {sp.total_amount} ⭐️ за @{esc(b['username'])} от "
                           f"{esc(m.from_user.full_name)} — до {until:%d.%m.%Y}")

    @r.message(Command("paysupport"))
    async def paysupport(m: Message, state: FSMContext):
        await state.set_state(PaySupport.text)
        await m.answer("Опишите одним сообщением, что случилось с оплатой, — его получит администратор фабрики. "
                       "Возврат возможен, если бот не работал по нашей вине. /cancel — отмена.")

    @r.message(PaySupport.text, F.text)
    async def paysupport_text(m: Message, state: FSMContext):
        await state.clear()
        await notify_admin(f"🆘 Вопрос по оплате от {esc(m.from_user.full_name)}:\n{esc(m.text[:1500])}\n\n"
                           f"Ответить: <code>/reply {m.from_user.id} </code>текст")
        await m.answer("Отправлено. Ответ придёт сюда, обычно в течение суток.")

    @r.message(Command("terms"))
    async def terms(m: Message):
        await m.answer(f"Условия: первые {TRIAL_DAYS} дней каждый бот работает бесплатно. Дальше — подписка "
                       f"{PRICE_STARS} ⭐️ за 30 дней с автопродлением. Без оплаты бот приостанавливается, "
                       "настройки и данные сохраняются. Отменить подписку можно в любой момент. Вопросы: /paysupport")

    @r.message(Command("myid"))
    async def myid(m: Message):
        await m.answer(f"Ваш Telegram ID: <code>{m.from_user.id}</code>")

    # ---- для владельца фабрики
    @r.message(Command("stats"))
    async def fstats(m: Message):
        if not ADMIN_ID or m.from_user.id != ADMIN_ID:
            return
        await m.answer(stats_text())

    @r.message(Command("reply"))
    async def freply(m: Message):
        if not ADMIN_ID or m.from_user.id != ADMIN_ID:
            return
        parts = (m.text or "").split(maxsplit=2)
        if len(parts) < 3 or not parts[1].isdigit():
            return await m.answer("Формат: /reply ID текст ответа")
        try:
            await FACTORY_BOT.send_message(int(parts[1]), "💬 Ответ поддержки:\n" + esc(parts[2]))
            await m.answer("Отправлено.")
        except TelegramAPIError as e:
            await m.answer(f"Не отправилось: {esc(str(e))}")

    @r.message(Command("backup"))
    async def fbackup(m: Message):
        if not ADMIN_ID or m.from_user.id != ADMIN_ID:
            return
        os.makedirs("backups", exist_ok=True)
        path = os.path.join("backups", "manual.db")
        dst = sqlite3.connect(path)
        DBI.c.backup(dst)
        dst.close()
        await m.answer_document(FSInputFile(path, filename=f"factory-{local_now():%Y-%m-%d}.db"),
                                caption="Копия базы. В ней токены ботов — не пересылайте её никому.")
        os.remove(path)

    # ---- мини-приложение
    @r.callback_query(F.data.startswith("appedit:"))
    async def app_edit(c: CallbackQuery, state: FSMContext):
        b = own(c)
        if not b:
            return await c.answer()
        await state.set_state(MiniApp.desc)
        await state.update_data(bot_id=b["id"], mode="edit")
        await c.message.answer("Что поменять в приложении? Напишите обычными словами, например: "
                               "<i>«сделай тёмную тему», «добавь раздел с акциями», «кнопки крупнее»</i>. /cancel — отмена.")
        await c.answer()

    @r.callback_query(F.data.startswith("appdel:"))
    async def app_del(c: CallbackQuery):
        b = own(c)
        if not b:
            return await c.answer()
        cfg_b = json.loads(b["config"])
        cfg_b.pop("webapp_url", None)
        DBI.x("UPDATE bots SET config=? WHERE id=?", json.dumps(cfg_b, ensure_ascii=False), b["id"])
        DBI.x("DELETE FROM webapps WHERE bot_id=?", b["id"])
        cb = RUNNING.get(b["id"])
        if cb:
            cb.cfg = cfg_b
            try:
                await cb.bot.set_chat_menu_button(menu_button=MenuButtonDefault())
            except TelegramAPIError:
                pass
        await c.message.edit_text(f"Мини-приложение у @{esc(b['username'])} убрано.")
        await c.answer()

    @r.callback_query(F.data.startswith("app:") | F.data.startswith("appnew:"))
    async def app_start(c: CallbackQuery, state: FSMContext):
        b = own(c)
        if not b:
            return await c.answer()
        cfg_b = json.loads(b["config"])
        hosted = DBI.q("SELECT 1 FROM webapps WHERE bot_id=?", b["id"])
        if cfg_b.get("webapp_url") and c.data.startswith("app:"):
            await c.message.answer(
                f"У @{esc(b['username'])} уже есть мини-приложение.",
                reply_markup=InlineKeyboardMarkup(inline_keyboard=[
                    [InlineKeyboardButton(text="👀 Открыть", web_app=WebAppInfo(url=cfg_b["webapp_url"]))],
                    ([InlineKeyboardButton(text="✏️ Изменить словами", callback_data=f"appedit:{b['id']}")] if hosted else []),
                    [InlineKeyboardButton(text="🆕 Сделать новое", callback_data=f"appnew:{b['id']}"),
                     InlineKeyboardButton(text="🗑 Убрать", callback_data=f"appdel:{b['id']}")]]))
            return await c.answer()
        await state.set_state(MiniApp.desc)
        await state.update_data(bot_id=b["id"], mode="new")
        await c.message.answer(
            f"Опишите мини-приложение для @{esc(b['username'])}. Например:\n"
            "<i>«меню пиццерии с корзиной», «игра-кликер про снежки», «калькулятор калорий», "
            "«трекер привычек на 30 дней», «викторина с таймером и рекордами»</i>.\n\n"
            "Если приложение уже размещено, просто пришлите ссылку https://… (или /cancel).")
        await c.answer()

    async def attach_url(m: Message, state: FSMContext, url: str):
        bid = (await state.get_data()).get("bot_id")
        b = DBI.bot(bid) if bid else None
        if not b or b["owner_id"] != m.from_user.id:
            return await state.clear()
        cfg = json.loads(b["config"])
        cfg["webapp_url"] = url
        cfg.setdefault("webapp_button", "📱 Открыть приложение")
        DBI.x("UPDATE bots SET config=? WHERE id=?", json.dumps(cfg, ensure_ascii=False), bid)
        cb = RUNNING.get(bid)
        if cb:
            cb.cfg = cfg
            try:
                await cb.bot.set_chat_menu_button(menu_button=MenuButtonWebApp(
                    text="Приложение", web_app=WebAppInfo(url=url)))
            except TelegramAPIError as e:
                log.warning("menu button: %s", e)
        await state.clear()
        await m.answer(f"✅ Мини-приложение подключено к @{esc(b['username'])}: кнопка «Приложение» "
                       "у поля ввода и кнопка после /start.", reply_markup=main_kb)

    @r.message(MiniApp.desc, F.text)
    async def app_desc(m: Message, state: FSMContext):
        text = m.text.strip()
        if re.fullmatch(r"https://\S+", text):
            return await attach_url(m, state, text)
        bid = (await state.get_data()).get("bot_id")
        b = DBI.bot(bid) if bid else None
        if not b or b["owner_id"] != m.from_user.id:
            return await state.clear()
        data = await state.get_data()
        editing = data.get("mode") == "edit"
        cur = DBI.q("SELECT html FROM webapps WHERE bot_id=?", bid) if editing else []
        wait = await m.answer("⏳ ИИ " + ("переделывает" if cur else "пишет") + " приложение, это до пары минут…")
        try:
            if cur:
                page = await ai_miniapp_edit(json.loads(b["config"]), cur[0]["html"], text[:2000])
            else:
                page = await ai_miniapp(json.loads(b["config"]), text[:3000])
        except AIError as e:
            return await wait.edit_text(f"Не получилось: {esc(e)}")
        except Exception as e:
            log.exception("miniapp")
            return await wait.edit_text(f"Ошибка ИИ: {esc(type(e).__name__)}. Попробуйте ещё раз.")
        await wait.delete()
        if PUBLIC_URL.startswith("https://"):
            url = publish_webapp(bid, page, text)
            await attach_url(m, state, url)
            return await m.answer(
                "Попробуйте прямо сейчас 👇 Чтобы поменять — «Мои боты» → «📱 Мини-приложение» → «✏️ Изменить словами».",
                reply_markup=InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
                    text="📱 Открыть приложение", web_app=WebAppInfo(url=url))]]))
        await m.answer_document(
            BufferedInputFile(page.encode("utf-8"), filename="index.html"),
            caption="Готово! Это ваше мини-приложение (одна страница).")
        await state.set_state(MiniApp.url)
        await m.answer(
            "Telegram открывает приложения только по ссылке https, поэтому его нужно разместить:\n"
            "1. Загрузите index.html на бесплатный хостинг страниц (например, GitHub Pages или Netlify).\n"
            "2. Пришлите сюда ссылку вида https://…\n\n"
            "Хотите другое приложение — опишите заново. Отмена — /cancel.")

    @r.message(MiniApp.url, F.text)
    async def app_url(m: Message, state: FSMContext):
        text = m.text.strip()
        if re.fullmatch(r"https://\S+", text):
            return await attach_url(m, state, text)
        await state.set_state(MiniApp.desc)
        await app_desc(m, state)

    # ---- всё остальное: подсказка вместо молчания
    @r.message()
    async def fallback(m: Message):
        await m.answer("Я фабрика ботов 🤖 Выберите, что сделать:", reply_markup=main_kb)

    return r


# --------------------------------------------------------------- main

async def main():
    global DBI, FACTORY_BOT
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s")
    if not FACTORY_TOKEN:
        raise SystemExit("Не задан FACTORY_TOKEN. Впишите токен в файл settings.txt (см. README_RU.md).")
    DBI = DB(DB_PATH)
    FACTORY_BOT = Bot(FACTORY_TOKEN, default=DefaultBotProperties(parse_mode="HTML"))
    for row in DBI.active_bots():
        cb = ChildBot(row)
        try:
            await cb.start()
            RUNNING[row["id"]] = cb
        except Exception:
            log.exception("cannot start bot %s", row["username"])
    asyncio.create_task(reminder_loop())
    asyncio.create_task(billing_loop())
    asyncio.create_task(backup_loop())
    if PUBLIC_URL.startswith("https://"):
        try:
            await start_web()
        except Exception:
            log.exception("mini-app hosting failed")
    global FACTORY_NAME
    try:
        FACTORY_NAME = (await asyncio.wait_for(FACTORY_BOT.get_me(), 10)).username or FACTORY_NAME
    except Exception:
        pass
    dp = Dispatcher(storage=MemoryStorage())
    dp.message.outer_middleware(SeenMiddleware())
    dp.callback_query.outer_middleware(SeenMiddleware())
    global ADMIN_BOT
    if ADMIN_BOT_TOKEN and ADMIN_ID:
        ADMIN_BOT = Bot(ADMIN_BOT_TOKEN, default=DefaultBotProperties(parse_mode="HTML"))
        adp = Dispatcher(storage=MemoryStorage())
        adp.include_router(autopost_router())
        adp.include_router(admin_router())
        asyncio.create_task(poll_forever(adp, ADMIN_BOT, "admin"))
    elif ADMIN_ID:
        dp.include_router(autopost_router())  # без отдельной админки — черновики приходят в чат фабрики
    dp.include_router(factory_router())
    asyncio.create_task(autopost_loop())
    log.info("factory started, %d bots running", len(RUNNING))
    await poll_forever(dp, FACTORY_BOT, "factory")


if __name__ == "__main__":
    asyncio.run(main())
