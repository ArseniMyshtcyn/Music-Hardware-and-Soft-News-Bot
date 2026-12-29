#!/usr/bin/env python3
"""
SynthNews bot — собирает новости о синтезаторах, драм-машинах, процессорах эффектов
и плагинах из RSS профильных сайтов и публикует их постами в Telegram-канал.

Запуск:
    python bot.py              # один проход (для cron / GitHub Actions)
    python bot.py --loop 900   # работать постоянно, проверять каждые 900 секунд
    python bot.py --dry-run    # ничего не публиковать, только показать посты в консоли
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import html
import json
import logging
import os
import re
import sys
import time
from calendar import timegm
from datetime import datetime
from zoneinfo import ZoneInfo
from difflib import SequenceMatcher
from pathlib import Path
from urllib.parse import parse_qsl, urlencode, urlsplit, urlunsplit

import feedparser
import httpx
import yaml
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parent
STATE_FILE = Path(os.getenv("STATE_FILE", ROOT / "state.json"))
SOURCES_FILE = Path(os.getenv("SOURCES_FILE", ROOT / "sources.yaml"))

TELEGRAM_TOKEN = os.getenv("TELEGRAM_BOT_TOKEN", "")
TELEGRAM_CHANNEL = os.getenv("TELEGRAM_CHANNEL", "")          # @mychannel или -100123...
ANTHROPIC_KEY = os.getenv("ANTHROPIC_API_KEY", "")
VK_TOKEN = os.getenv("VK_TOKEN", "")                           # необязательно: дублировать посты в группу ВК
VK_GROUP_ID = os.getenv("VK_GROUP_ID", "").lstrip("-")
ANTHROPIC_MODEL = os.getenv("ANTHROPIC_MODEL", "claude-haiku-5-5")

MAX_POSTS_PER_RUN = int(os.getenv("MAX_POSTS_PER_RUN", "10"))   # чтобы не заспамить канал
MAX_AI_CALLS_PER_RUN = int(os.getenv("MAX_AI_CALLS_PER_RUN", "40"))
MAX_AGE_HOURS = float(os.getenv("MAX_AGE_HOURS", "36"))        # старее — игнорируем
# Скидки: digest — копить и раз в день публиковать одним списком; posts — отдельными постами; off — не публиковать
DEALS_MODE = os.getenv("DEALS_MODE", "posts" if os.getenv("INCLUDE_DEALS") == "1" else "digest")
DIGEST_HOUR = int(os.getenv("DIGEST_HOUR", "8"))                # с какого часа утра публиковать подборку скидок
TIMEZONE = os.getenv("TIMEZONE", "Europe/Paris")
DIGEST_MAX_ITEMS = int(os.getenv("DIGEST_MAX_ITEMS", "25"))
POST_DELAY_SEC = float(os.getenv("POST_DELAY_SEC", "4"))
# Софт: чтобы канал не утонул в потоке плагинов
SOFT_POSTS_PER_RUN = int(os.getenv("SOFT_POSTS_PER_RUN", "2"))
SOFT_POSTS_PER_DAY = int(os.getenv("SOFT_POSTS_PER_DAY", "6"))
SOFT_MIN_IMPORTANCE = int(os.getenv("SOFT_MIN_IMPORTANCE", "4"))   # из 5
# Цена Claude Haiku 5.5, $ за миллион токенов — для подсчёта расходов
PRICE_IN = float(os.getenv("PRICE_IN_PER_MTOK", "0.10"))
PRICE_OUT = float(os.getenv("PRICE_OUT_PER_MTOK", "0.50"))
MONTHLY_LIMIT_USD = float(os.getenv("MONTHLY_LIMIT_USD", "5"))
USAGE = {"in": 0, "out": 0, "calls": 0}   # расход за текущий запуск
DEDUP_WINDOW_HOURS = 24 * 7
STATE_KEEP_DAYS = 21

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/130.0 Safari/537.36"
)

log = logging.getLogger("synthbot")


# ----------------------------------------------------------------------------- state

def load_state() -> dict:
    if STATE_FILE.exists():
        try:
            return json.loads(STATE_FILE.read_text("utf-8"))
        except json.JSONDecodeError:
            log.warning("state.json повреждён — начинаю заново")
    return {"bootstrapped": False, "seen": {}, "recent": [], "deals": [], "last_digest": ""}


DRY_RUN = False


def save_state(state: dict) -> None:
    if DRY_RUN:
        return
    now = time.time()
    state["seen"] = {k: v for k, v in state["seen"].items()
                     if now - v < STATE_KEEP_DAYS * 86400}
    state["recent"] = [r for r in state["recent"]
                       if now - r["ts"] < DEDUP_WINDOW_HOURS * 3600]
    state["deals"] = [d for d in state.get("deals", []) if now - d["ts"] < 3 * 86400]
    tmp = STATE_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, ensure_ascii=False, indent=1), "utf-8")
    tmp.replace(STATE_FILE)


# ----------------------------------------------------------------------------- helpers

TRACKING_PARAMS = re.compile(r"^(utm_|fbclid|gclid|mc_|ref$|source$)")


def normalize_url(url: str) -> str:
    parts = urlsplit(url.strip())
    query = [(k, v) for k, v in parse_qsl(parts.query) if not TRACKING_PARAMS.match(k)]
    path = parts.path.rstrip("/") or "/"
    return urlunsplit((parts.scheme.lower(), parts.netloc.lower().removeprefix("www."),
                       path, urlencode(query), ""))


def item_id(url: str) -> str:
    return hashlib.sha1(normalize_url(url).encode()).hexdigest()[:16]


def strip_html(text: str) -> str:
    text = BeautifulSoup(text or "", "html.parser").get_text(" ")
    return re.sub(r"\s+", " ", text).strip()


def norm_title(title: str) -> str:
    t = title.lower()
    t = re.sub(r"[^\w\s]", " ", t)
    stop = {"the", "a", "an", "new", "announces", "announced", "releases", "released",
            "launches", "unveils", "introduces", "is", "now", "available", "with", "and",
            "for", "of", "its", "gets", "update", "v", "by"}
    return " ".join(w for w in t.split() if w not in stop)


def norm_key(key: str) -> str:
    """«Behringer Pro-VS Mini» и «behringer pro vs mini» — один продукт."""
    return re.sub(r"[^0-9a-zа-яё]", "", (key or "").lower())


def is_duplicate(state: dict, key: str, title: str) -> bool:
    """Одна и та же новость часто выходит на 3–5 сайтах. Публикуем только первую."""
    nt = norm_title(title)
    nk = norm_key(key)
    for r in state["recent"]:
        rk = norm_key(r.get("key", ""))
        if nk and rk and min(len(nk), len(rk)) >= 8 and (nk == rk or nk.endswith(rk) or rk.endswith(nk)):
            return True
        if SequenceMatcher(None, nt, r.get("title", "")).ratio() > 0.72:
            return True
    return False


def remember(state: dict, key: str, title: str) -> None:
    state["recent"].append({"key": key, "title": norm_title(title), "ts": time.time()})


# ----------------------------------------------------------------------------- feeds

def fetch_feed(client: httpx.Client, src: dict, cache: dict | None = None) -> list[dict]:
    """Скачивает ленту. Условный запрос (ETag/Last-Modified): если лента не менялась,
    сайт отвечает коротким 304 — так мы меньше нагружаем сайты и реже ловим 429."""
    c = (cache or {}).get(src["name"], {})
    headers = {}
    if c.get("etag"):
        headers["If-None-Match"] = c["etag"]
    if c.get("lm"):
        headers["If-Modified-Since"] = c["lm"]
    try:
        r = client.get(src["url"], headers=headers)
        if r.status_code == 304:
            log.info("%-24s без изменений", src["name"])
            return []
        r.raise_for_status()
    except Exception as e:  # noqa: BLE001
        log.warning("Источник %s недоступен: %s", src["name"], e)
        return []
    if cache is not None:
        cache[src["name"]] = {"etag": r.headers.get("etag", ""), "lm": r.headers.get("last-modified", "")}
    feed = feedparser.parse(r.content)
    items = []
    for e in feed.entries:
        link = e.get("link")
        title = strip_html(e.get("title", ""))
        if not link or not title:
            continue
        ts_struct = e.get("published_parsed") or e.get("updated_parsed")
        ts = timegm(ts_struct) if ts_struct else time.time()
        content = ""
        if e.get("content"):
            content = e.content[0].get("value", "")
        content = content or e.get("summary", "")
        items.append({
            "source": src["name"],
            "filter": src.get("filter", "all"),
            "url": link,
            "id": item_id(link),
            "title": title,
            "summary": strip_html(content)[:3000],
            "image": image_from_entry(e, content),
            "ts": ts,
        })
    log.info("%-24s %d записей", src["name"], len(items))
    return items


def image_from_entry(e, content_html: str) -> str | None:
    for m in e.get("media_content", []) + e.get("media_thumbnail", []):
        if m.get("url") and not m.get("url", "").endswith(".mp4"):
            return m["url"]
    for enc in e.get("enclosures", []):
        if enc.get("type", "").startswith("image") and enc.get("href"):
            return enc["href"]
    img = BeautifulSoup(content_html or "", "html.parser").find("img")
    if img and img.get("src", "").startswith("http"):
        return img["src"]
    return None


DEAL_RE = re.compile(r"(\bsave\s+(up to\s+)?\d+\s*%|\d+\s*%\s*off\b|\bsale\b|\bdeal\b|"
                     r"\bdiscount|black friday|cyber monday|\bbundle offer|\bintro price)", re.I)


# Короткие распродажи («24 часа», «только сегодня»): к вечерней/утренней подборке они уже закончатся,
# поэтому такие скидки публикуются сразу отдельным постом.
FLASH_RE = re.compile(r"(\b24[- ]hours? (only|sale|deal|flash)|\bfor 24 hours\b|\b48[- ]hours? (only|sale|deal)|"
                      r"\bflash (sale|deal)|\btoday only\b|\bends today\b|\bone[- ]day only\b|"
                      r"\b1[- ]day (sale|deal)\b|\bends tonight\b)", re.I)


def classify(item: dict, keywords: list[str], blocklist: list[str]) -> str:
    """'drop' — не по теме, 'deal' — скидка (в подборку), 'news' — отдельный пост."""
    text = f"{item['title']} {item['summary'][:600]}".lower()
    if any(b.lower() in text for b in blocklist):
        return "drop"
    if item["filter"] == "keywords" and not any(
            re.search(rf"\b{re.escape(k.lower())}\b", text) for k in keywords):
        return "drop"
    # Скидки узнаём по заголовку ещё до ИИ — их много (особенно на Rekkerd), это экономит запросы.
    # Бесплатные плагины — это не скидка, а отдельная новость.
    if DEALS_MODE != "posts" and DEAL_RE.search(item["title"]) and "free" not in item["title"].lower():
        if DEALS_MODE == "off":
            return "drop"
        if FLASH_RE.search(f"{item['title']} {item['summary'][:400]}"):
            item["flash"] = True
            return "news"
        return "deal"
    return "news"


def add_deal(state: dict, item: dict) -> None:
    nt = norm_title(item["title"])
    for d in state["deals"]:
        if d["id"] == item["id"] or SequenceMatcher(None, nt, norm_title(d["title"])).ratio() > 0.72:
            return
    state["deals"].append({"id": item["id"], "title": item["title"], "url": item["url"],
                           "source": item["source"], "summary": item["summary"][:400],
                           "ts": item["ts"]})


def fetch_article(client: httpx.Client, url: str) -> tuple[str, str | None]:
    """Текст статьи (для ИИ) и og:image."""
    try:
        r = client.get(url)
        r.raise_for_status()
    except Exception as e:  # noqa: BLE001
        log.debug("Не открыл статью %s: %s", url, e)
        return "", None
    soup = BeautifulSoup(r.text, "html.parser")
    og = soup.find("meta", property="og:image") or soup.find("meta", attrs={"name": "twitter:image"})
    image = og.get("content") if og and og.get("content", "").startswith("http") else None
    for tag in soup(["script", "style", "nav", "header", "footer", "aside", "form"]):
        tag.decompose()
    root = soup.find("article") or soup.find("main") or soup
    paras = [p.get_text(" ", strip=True) for p in root.find_all(["p", "li"])]
    text = "\n".join(p for p in paras if len(p) > 40)
    return text[:6000], image


# ----------------------------------------------------------------------------- AI

AI_PROMPT = """Ты редактор русскоязычного Telegram-канала о музыкальном железе и плагинах:
синтезаторы, драм-машины, грувбоксы, семплеры, eurorack, процессоры и педали эффектов;
студийное железо — модули 500-й серии, компрессоры, эквалайзеры, преампы, канальные линейки,
19" рэковый outboard (ревербераторы, дилеи, сумматоры, ленточные эмуляторы);
студийные микрофоны, студийные мониторы, студийные наушники, аудиоинтерфейсы и АЦП/ЦАП.
Наушники оценивай по назначению модели, а не по бренду: подходят модели для студии, сведения,
мастеринга и мониторинга (в том числе от hi-fi брендов вроде Audeze, Focal, Sennheiser, если модель
студийная или признанный инструмент для сведения); НЕ подходят модели только для прослушивания —
беспроводные, портативные, аудиофильские «для меломанов», плееры и hi-fi усилители.
Канал — для тех, кто делает музыку, а не только слушает её;
MIDI-клавиатуры и MIDI-контроллеры (пэды, фейдеры, контроллеры для DAW);
а также VST/AU-плагины (инструменты и обработка).

Ниже новость с сайта {source}. Проанализируй её и верни ТОЛЬКО JSON без пояснений:
{{
  "relevant": true/false,   // false, если это не анонс/обновление/релиз инструмента или эффекта
                            // (интервью, некрологи, статьи-подборки, туториалы, гитары,
                            //  массовые беспроводные наушники и Bluetooth-колонки,
                            //  новости софта DAW без новых плагинов,
                            //  видео-демо и обзоры давно продающихся устройств и т.п.)
                            // ФИЛЬТР ПО ПРОИЗВОДИТЕЛЮ — РАЗНЫЙ ДЛЯ ЖЕЛЕЗА И СОФТА.
                            // ЖЕЛЕЗО (реальные физические устройства: синты, драм-машины, eurorack-модули,
                            // приборы обработки, студийное оборудование) — важно ВСЁ новое, в том числе
                            // дебютные устройства новых и маленьких производителей. «Новый производитель»
                            // для железа НЕ причина отсеивать: достаточно, чтобы устройство было реальным и его
                            // можно было купить или предзаказать (сайт, магазин, дилеры, краудфандинг).
                            // СОФТ (плагины, приложения) — только состоявшиеся разработчики: известные студии
                            // и небольшие разработчики с историей больше года. relevant=false для дебютных
                            // плагинов неизвестных авторов, хобби-проектов, синтезаторов и музыкальных
                            // приложений для устройств, изначально не предназначенных для музыки (портативные
                            // игровые консоли вроде TrimUI/Anbernic/Miyoo, калькуляторы, умные часы и т.п.),
                            // и всего, что похоже на сгенерированный ИИ продукт.
                            // НЕ подходят: самоделки в одном экземпляре, концепты и прототипы без планов продаж.
  "kind": "release" | "update" | "free" | "deal" | "other",
  "category": "hardware" | "studio" | "software",   // studio = 500-я серия, компрессоры, EQ, преампы, outboard, микрофоны, мониторы, наушники, интерфейсы
  "product_key": "производитель модель, латиницей, в нижнем регистре, напр. 'korg minilogue xd'",
  "title": "короткий заголовок по-русски, до 90 символов, название продукта латиницей",
  "summary": "2–4 предложения по-русски: что это, главные функции, чем интересно. Только факты из текста.",
  "price": "цена и доступность, если указаны в тексте, иначе пустая строка",
  "importance": 1-5,        // насколько новость интересна музыкантам. Главное — КТО делает продукт:
                            // 5 — новый продукт или крупная версия от топ-разработчика (u-he, Arturia,
                            //     Native Instruments, Spectrasonics, FabFilter, Valhalla, Soundtoys, Xfer,
                            //     Kilohearts, Output, UVI, Softube, Eventide, Universal Audio, Plugin Alliance,
                            //     iZotope, Baby Audio, Cableguys, Applied Acoustics, Madrona Labs, Tracktion,
                            //     Vital, Surge, Bitwig, Ableton и подобные признанные студии);
                            // 4 — заметное обновление продукта топ-разработчика; официальные или профессиональные
                            //     звуковые наборы для флагманских синтезаторов от известных студий
                            //     (например, пресеты Expressive E для u-he Zebra 3); сильная новинка от
                            //     известного небольшого разработчика;
                            // 3 — интересная новинка толкового небольшого разработчика с внятной идеей,
                            //     сильный бесплатный плагин;
                            // 2 — плагин от неизвестного автора, очередной клон (ещё одна эмуляция TB-303,
                            //     LA-2A, 1176 и т.п. без особой идеи), мелкое обновление, рядовые пакеты
                            //     пресетов и сэмплов от неизвестных авторов, рядовые библиотеки для Kontakt;
                            // 1 — поделка, сгенерированный ИИ «навайбкоженный» плагин, бессодержательная новость
  "hashtags": ["3–5 тегов без #, латиница или кириллица, напр. синтезатор, драммашина, eurorack, компрессор, эквалайзер, 500series, outboard, микрофон, мониторы, наушники, аудиоинтерфейс, midi, миди-клавиатура, vst, бесплатно, neve"]
}}

Для железа поле importance не важно: такие новости публикуются все.
НЕТ СОДЕРЖАНИЯ → relevant=false (reason «нет содержания»): если в тексте нет внятной информации
о том, что это за продукт и что в нём нового — например, это только ссылка на карточку товара
в магазине, встроенное видео без описания, пара строк без фактов. Также relevant=false
(reason «не новинка»), если продукт давно продаётся и в тексте нет реальной новости о нём
(нового релиза, версии, цены, даты выхода).
В summary НИКОГДА не пиши о самом тексте или его нехватке («в тексте нет», «известно только»,
«подробностей нет», «из новости неясно») — либо пиши факты о продукте, либо ставь relevant=false.
НЕ РЕЛИЗ → relevant=false (reason «альфа/бета, не релиз»): анонсы закрытого или открытого
альфа- и бета-тестирования, «скоро», «в разработке», тизеры без даты и цены.
Добавь поле "brand": производитель/разработчик латиницей в нижнем регистре, коротко
(например «tal», «u-he», «korg», «the usual suspects»).
Поля title и summary заполняй всегда, даже если relevant=false.
Добавь поле "reason": если relevant=false — короткая причина по-русски (до 6 слов,
например «неизвестный производитель», «хобби-проект для консоли», «видео-демо старого синта»),
иначе пустая строка.
Правила: ничего не выдумывай — если цены или дат нет в тексте, не пиши их.
Без восклицательных знаков и рекламных штампов. Технические термины (VCO, VCF, MIDI, CV) оставляй как есть.

Заголовок: {title}
Текст:
{text}
"""


def count_usage(msg) -> None:
    u = getattr(msg, "usage", None)
    if u:
        USAGE["in"] += (getattr(u, "input_tokens", 0) or 0) + (getattr(u, "cache_read_input_tokens", 0) or 0) \
            + (getattr(u, "cache_creation_input_tokens", 0) or 0)
        USAGE["out"] += getattr(u, "output_tokens", 0) or 0
    USAGE["calls"] += 1


def record_usage(state: dict, posted: int) -> None:
    """Добавляет расход этого запуска в статистику по дням (state['stats'])."""
    day = datetime.now(ZoneInfo(TIMEZONE)).date().isoformat()
    stats = state.setdefault("stats", {})
    d = stats.setdefault(day, {"usd": 0.0, "calls": 0, "posts": 0})
    d["usd"] = round(d["usd"] + USAGE["in"] / 1e6 * PRICE_IN + USAGE["out"] / 1e6 * PRICE_OUT, 6)
    d["calls"] += USAGE["calls"]
    d["posts"] += posted
    for k in sorted(stats)[:-62]:          # храним ~2 месяца
        del stats[k]
    USAGE.update({"in": 0, "out": 0, "calls": 0})


def send_daily_stats(state: dict, tg: "Telegram") -> None:
    """Раз в день утром — сводка админу: посты и расход Claude API за вчера и за месяц."""
    chat = state.get("admin_chat")
    local = datetime.now(ZoneInfo(TIMEZONE))
    today = local.date().isoformat()
    if not chat or local.hour < DIGEST_HOUR or state.get("last_stats") == today:
        return
    stats = state.get("stats", {})
    from datetime import timedelta
    y = (local.date() - timedelta(days=1)).isoformat()
    yd = stats.get(y, {"usd": 0, "calls": 0, "posts": 0})
    month = local.strftime("%Y-%m")
    m_usd = sum(v["usd"] for k, v in stats.items() if k.startswith(month))
    m_posts = sum(v["posts"] for k, v in stats.items() if k.startswith(month))
    import calendar
    dim = calendar.monthrange(local.year, local.month)[1]
    forecast = m_usd / local.day * dim if m_usd else yd["usd"] * dim
    text = (f"📊 Сводка за вчера ({y[8:10]}.{y[5:7]}): постов {yd['posts']}, "
            f"запросов к Claude {yd['calls']}, расход ≈ ${yd['usd']:.3f}\n"
            f"С начала месяца: постов {m_posts}, расход ≈ ${m_usd:.2f} из лимита ${MONTHLY_LIMIT_USD:.0f}"
            f" (прогноз на месяц ≈ ${forecast:.2f})\n"
            f"Это оценка по токенам; точная сумма — в консоли Claude.")
    if tg.request("sendMessage", {"chat_id": chat, "text": text, "disable_notification": True}):
        state["last_stats"] = today


def parse_json_obj(raw: str) -> dict | None:
    """Достаёт JSON-объект из ответа модели: терпит ```-обёртку и //-комментарии."""
    m = re.search(r"\{.*\}", raw or "", re.S)
    if not m:
        return None
    body = m.group(0)
    for candidate in (body, re.sub(r"(?m)\s//[^\n\"]*$", "", body)):
        try:
            return json.loads(candidate)
        except json.JSONDecodeError:
            continue
    return None


def ai_analyze(client, item: dict, article_text: str) -> dict | None:
    text = article_text or item["summary"]
    prompt = AI_PROMPT.format(source=item["source"], title=item["title"], text=text[:5000])
    try:
        msg = client.messages.create(
            model=ANTHROPIC_MODEL,
            max_tokens=2500,
            messages=[{"role": "user", "content": prompt}],
        )
        count_usage(msg)
        raw = "".join(b.text for b in msg.content if getattr(b, "type", "") == "text")
        data = parse_json_obj(raw)
        if data is None:
            log.warning("ИИ вернул не JSON на «%s» (stop=%s, блоки=%s): %r", item["title"],
                        getattr(msg, "stop_reason", "?"),
                        [getattr(b, "type", "?") for b in msg.content], raw[:300])
        return data
    except Exception as e:  # noqa: BLE001
        status = getattr(e, "status_code", None)
        if status in (400, 401, 403):
            # Закончился баланс, неверный или отозванный ключ — повтор не поможет,
            # публикуем без пересказа, чтобы канал не замолкал
            log.error("Claude API недоступен (%s): %s — публикую без пересказа", status, e)
            return {"_fallback": True}
        log.warning("Ошибка ИИ на «%s»: %s", item["title"], e)
        return None


# ----------------------------------------------------------------------------- formatting

HW_TAGS = {
    "drum machine": "драммашина", "groovebox": "грувбокс", "eurorack": "eurorack",
    "sampler": "семплер", "pedal": "педаль", "sequencer": "секвенсор",
    "compressor": "компрессор", "equalizer": "эквалайзер", " eq ": "эквалайзер",
    "500 series": "500series", "500-series": "500series", "preamp": "преамп",
    "rackmount": "outboard", "outboard": "outboard",
    "microphone": "микрофон", "studio monitor": "мониторы", "monitors": "мониторы",
    "headphone": "наушники", "audio interface": "аудиоинтерфейс", "converter": "аудиоинтерфейс",
    "midi keyboard": "midi", "midi controller": "midi", "keyboard controller": "midi",
}
STUDIO_WORDS = ("500 series", "500-series", "lunchbox", "compressor", "equalizer", " eq ",
                "preamp", "channel strip", "outboard", "rackmount", "1u", "2u", "summing",
                "microphone", "studio monitor", "monitors", "headphone", "audio interface",
                "converter")


def fallback_analysis(item: dict) -> dict:
    """Пост без ИИ: оригинальный заголовок + выдержка."""
    text = f"{item['title']} {item['summary']}".lower()
    software = any(w in text for w in ("vst", "plugin", "plug-in", " au ", "aax", "clap", "daw", "ios app"))
    studio = not software and any(w in text for w in STUDIO_WORDS)
    category = "software" if software else "studio" if studio else "hardware"
    tags = {"software": ["vst"], "studio": ["студийноежелезо"], "hardware": ["синтезатор"]}[category]
    tags += [t for k, t in HW_TAGS.items() if k in text]
    if "free" in text:
        tags.append("бесплатно")
    summary = item["summary"]
    if len(summary) > 380:
        summary = summary[:380].rsplit(" ", 1)[0] + "…"
    return {
        "relevant": True, "kind": "release",
        "category": category,
        "product_key": "", "title": item["title"], "summary": summary,
        "price": "", "hashtags": tags[:5], "importance": 3,
    }


def build_post(item: dict, a: dict) -> str:
    if item.get("flash"):
        a = {**a, "title": "Только сутки: " + a["title"].strip()} if "сутк" not in a["title"].lower() else a
    icon = "⚡" if item.get("flash") else {"free": "🎁", "deal": "🏷", "update": "🔄"}.get(
        a.get("kind"),
        {"software": "💻", "studio": "🎚"}.get(a.get("category"), "🎛"))
    e = html.escape
    parts = [f"{icon} <b>{e(a['title'].strip())}</b>", "", e(a["summary"].strip())]
    if a.get("price"):
        parts += ["", f"💰 {e(a['price'].strip())}"]
    parts += ["", f'🔗 <a href="{e(item["url"], quote=True)}">{e(item["source"])}</a>']
    tags = ["софт" if a.get("category") == "software" else "железо"]
    for t in a.get("hashtags", [])[:5]:
        t = re.sub(r"[^\w]", "", str(t).lower())
        if t and t not in tags:
            tags.append(t)
    if tags:
        parts += ["", " ".join(f"#{t}" for t in tags[:6])]
    return "\n".join(parts)


# ----------------------------------------------------------------------------- deals digest

DIGEST_PROMPT = """Ты редактор русскоязычного Telegram-канала о синтезаторах, драм-машинах, студийном железе
(outboard, 500-я серия, микрофоны, мониторы, интерфейсы) и плагинах.
Сегодня {today}. Ниже пронумерованный список скидок, собранных за сутки. Для каждой подходящей скидки напиши одну
короткую строку по-русски: «Название продукта — размер скидки или цена, срок, если указан».
Название продукта и производителя оставляй латиницей. Только факты из текста, ничего не выдумывай.
Если в тексте указан срок и он уже прошёл к сегодняшнему дню — выброси такую скидку.
Выброси скидки не по теме канала (гитары, бытовая техника, курсы и т.п.) и повторы одной и той же акции.
Верни ТОЛЬКО JSON-массив: [{{"i": номер, "line": "строка"}}, ...], самые интересные — первыми.

{items}
"""

MONTHS = ["января", "февраля", "марта", "апреля", "мая", "июня", "июля", "августа",
          "сентября", "октября", "ноября", "декабря"]


def digest_lines(ai, deals: list[dict]) -> list[tuple[dict, str]]:
    if ai:
        listing = "\n\n".join(f"{n}. {d['title']} ({d['source']})\n{d['summary']}"
                               for n, d in enumerate(deals, 1))
        try:
            msg = ai.messages.create(model=ANTHROPIC_MODEL, max_tokens=2500,
                                     messages=[{"role": "user",
                                                "content": DIGEST_PROMPT.format(
                                                    items=listing,
                                                    today=datetime.now(ZoneInfo(TIMEZONE)).strftime("%d.%m.%Y"))}])
            count_usage(msg)
            raw = "".join(b.text for b in msg.content if getattr(b, "type", "") == "text")
            m = re.search(r"\[.*\]", raw, re.S)
            rows = json.loads(m.group(0)) if m else []
            out = []
            for r in rows:
                i = int(r.get("i", 0)) - 1
                if 0 <= i < len(deals) and r.get("line"):
                    out.append((deals[i], str(r["line"]).strip()))
            return out
        except Exception as e:  # noqa: BLE001
            log.warning("ИИ не смог собрать подборку скидок, публикую заголовки: %s", e)
    return [(d, d["title"]) for d in deals]


def build_digest(lines: list[tuple[dict, str]], day: datetime) -> str:
    e = html.escape
    head = f"🏷 <b>Скидки дня — {day.day} {MONTHS[day.month - 1]}</b>\n"
    body, total = [], len(head) + 40
    for n, (d, line) in enumerate(lines[:DIGEST_MAX_ITEMS]):
        row = f'• {e(line)} — <a href="{e(d["url"], quote=True)}">{e(d["source"])}</a>'
        if total + len(row) > 3900:       # лимит сообщения Telegram — 4096 символов
            body.append(f"…и ещё {len(lines) - n}")
            break
        body.append(row)
        total += len(row) + 1
    return head + "\n" + "\n".join(body) + "\n\n#скидки"


def maybe_post_digest(state: dict, tg: "Telegram", ai) -> None:
    """Первый запуск после DIGEST_HOUR по местному времени публикует подборку скидок за сутки."""
    if DEALS_MODE != "digest":
        return
    local = datetime.now(ZoneInfo(TIMEZONE))
    today = local.date().isoformat()
    if local.hour < DIGEST_HOUR or state.get("last_digest") == today:
        return
    deals = sorted(state["deals"], key=lambda d: d["ts"])
    if deals:
        lines = digest_lines(ai, deals)
        if lines and not tg.post(build_digest(lines, local), None, preview=False):
            return                         # не получилось — попробуем в следующий запуск
        log.info("Подборка скидок: %d из %d", len(lines), len(deals))
    state["deals"] = []
    state["last_digest"] = today
    save_state(state)


# ----------------------------------------------------------------------------- telegram

class Telegram:
    def __init__(self, token: str, chat: str, dry_run: bool):
        self.api = f"https://api.telegram.org/bot{token}"
        self.chat = chat
        self.dry = dry_run
        self.http = httpx.Client(timeout=30)
        self.sent = 0   # со звуком приходит только первый пост пачки, остальные — тихо
        self.mirrors: list = []

    def _call(self, method: str, payload: dict) -> bool:
        for _ in range(3):
            r = self.http.post(f"{self.api}/{method}", data=payload)
            data = r.json()
            if data.get("ok"):
                return True
            retry = data.get("parameters", {}).get("retry_after")
            if retry:
                log.info("Telegram просит подождать %s с", retry)
                time.sleep(retry + 1)
                continue
            log.warning("Telegram %s: %s", method, data.get("description"))
            return False
        return False

    def request(self, method: str, payload: dict) -> dict | None:
        """Вызов Bot API с ответом (для getUpdates, getChatMember и т.п.)."""
        if self.dry:
            return None
        try:
            data = self.http.post(f"{self.api}/{method}", json=payload).json()
        except Exception as e:  # noqa: BLE001
            log.warning("Telegram %s: %s", method, e)
            return None
        if not data.get("ok"):
            log.info("Telegram %s: %s", method, data.get("description"))
            return None
        return data.get("result")

    def post(self, text: str, image: str | None, preview: bool = True,
             link: str | None = None) -> bool:
        ok = self._post(text, image, preview)
        if ok:
            self.sent += 1
            for m in self.mirrors:      # ВК и др.: ошибка там не мешает Telegram
                try:
                    m.post(text, link)
                except Exception as e:  # noqa: BLE001
                    log.warning("%s: не удалось продублировать пост: %s", m.name, e)
        return ok

    def _post(self, text: str, image: str | None, preview: bool = True) -> bool:
        silent = "true" if self.sent > 0 else "false"
        if self.dry:
            print("\n" + "=" * 70 + f"\n[фото: {image or '—'}]\n{text}\n")
            return True
        # Подпись к фото ограничена 1024 символами
        if image and len(text) <= 1024:
            if self._call("sendPhoto", {"chat_id": self.chat, "photo": image,
                                        "caption": text, "parse_mode": "HTML",
                                        "disable_notification": silent}):
                return True
        return self._call("sendMessage", {"chat_id": self.chat, "text": text,
                                          "parse_mode": "HTML",
                                          "disable_web_page_preview": "false" if preview else "true",
                                          "disable_notification": silent})


# ----------------------------------------------------------------------------- VK

def html_to_plain(text: str, inline_links: bool) -> str:
    """Пост для Telegram (HTML) → обычный текст для ВК."""
    def link(m):
        url, label = html.unescape(m.group(1)), m.group(2)
        return f"{label}: {url}" if inline_links else label
    text = re.sub(r'<a href="([^"]+)">(.*?)</a>', link, text)
    text = re.sub(r"<[^>]+>", "", text)
    return html.unescape(text)


class VK:
    """Дублирует посты на стену группы ВКонтакте. Нужен ключ с правом wall (см. README)."""
    name = "ВКонтакте"

    def __init__(self, token: str, group_id: str, dry_run: bool):
        self.token, self.group_id, self.dry = token, group_id, dry_run
        self.http = httpx.Client(timeout=30)
        self.disabled = False

    def post(self, text: str, link: str | None) -> None:
        if self.disabled:
            return
        # Одна ссылка — прикрепляем её: ВК сам покажет превью с картинкой.
        # Подборка скидок — ссылки остаются в тексте.
        message = html_to_plain(text, inline_links=link is None)
        if link:
            message = message.replace("🔗 ", "🔗 Источник — ")
        params = {"owner_id": f"-{self.group_id}", "from_group": 1, "message": message,
                  "access_token": self.token, "v": "5.199"}
        if link:
            params["attachments"] = link
        if self.dry:
            print(f"[ВК] {message[:120]}… {link or ''}")
            return
        data = self.http.post("https://api.vk.com/method/wall.post", data=params).json()
        if "error" in data:
            err = data["error"]
            log.warning("ВК отказал (%s): %s", err.get("error_code"), err.get("error_msg"))
            if err.get("error_code") in (5, 15, 27, 28):   # ключ неверный или без прав
                self.disabled = True   # не повторяем до следующего запуска
        else:
            log.info("ВК: опубликовано")


# ----------------------------------------------------------------------------- архив новостей

ARCHIVE_DIR = Path(os.getenv("ARCHIVE_DIR", ROOT / "archive"))
ARCHIVE_ROWS: list[list] = []
ARCHIVE_HEADER = ["дата", "время", "источник", "заголовок", "решение", "причина",
                  "категория", "важность", "ссылка"]


def archive(item: dict, decision: str, reason: str = "", a: dict | None = None) -> None:
    """Каждая новость, которую увидел бот, — строка в archive/ГГГГ-ММ.csv."""
    t = datetime.now(ZoneInfo(TIMEZONE))
    a = a or {}
    cat = {"software": "софт", "hardware": "железо", "studio": "железо"}.get(a.get("category"), "")
    ARCHIVE_ROWS.append([t.strftime("%Y-%m-%d"), t.strftime("%H:%M"), item.get("source", ""),
                         a.get("title") or item.get("title", ""), decision, reason, cat,
                         a.get("importance", "") if cat == "софт" else "", item.get("url", "")])


def flush_archive() -> None:
    if DRY_RUN or not ARCHIVE_ROWS:
        ARCHIVE_ROWS.clear()
        return
    ARCHIVE_DIR.mkdir(exist_ok=True)
    by_month: dict[str, list] = {}
    for r in ARCHIVE_ROWS:
        by_month.setdefault(r[0][:7], []).append(r)
    for month, rows in by_month.items():
        f = ARCHIVE_DIR / f"{month}.csv"
        new = not f.exists()
        with f.open("a", newline="", encoding="utf-8") as fh:
            w = csv.writer(fh)
            if new:
                w.writerow(ARCHIVE_HEADER)
            w.writerows(rows)
    ARCHIVE_ROWS.clear()


# ----------------------------------------------------------------------------- отсеянное → админу в личку

REVIEW_KEEP_DAYS = 3


# Явный мусор не показываем админу — только записываем в журнал
NOISE_REASONS = ("нет содержания", "не новинка", "видео-демо", "подборка", "статья-подборка",
                 "обзор", "интервью", "урок", "туториал")


def remember_rejected(state: dict, item: dict, a: dict | None, reason: str, image: str | None) -> None:
    if any(n in reason.lower() for n in NOISE_REASONS):
        return
    rid = item["id"]
    state.setdefault("rejected", {})[rid] = {
        "id": rid, "title": item["title"], "url": item["url"], "source": item["source"],
        "summary": item["summary"][:600], "image": image, "ts": item["ts"], "reason": reason,
        "a": a, "reported": False, "approved": False, "at": time.time(),
    }


def process_updates(state: dict, tg: "Telegram") -> None:
    """Читает, что админ написал боту или нажал: /start — регистрация, кнопки — одобрение."""
    upd = tg.request("getUpdates", {"offset": state.get("tg_offset", 0), "timeout": 0,
                                     "allowed_updates": ["message", "callback_query"]})
    for u in upd or []:
        state["tg_offset"] = u["update_id"] + 1
        msg, cb = u.get("message"), u.get("callback_query")
        if msg and msg.get("chat", {}).get("type") == "private":
            uid = msg["from"]["id"]
            if (msg.get("text") or "").startswith("/start"):
                member = tg.request("getChatMember", {"chat_id": tg.chat, "user_id": uid})
                if member and member.get("status") in ("creator", "administrator"):
                    state["admin_chat"] = msg["chat"]["id"]
                    tg.request("sendMessage", {"chat_id": uid, "text":
                        "Готово. После каждого запуска буду присылать сюда новости, которые я отсеял. "
                        "Нажмите номер под списком — и я опубликую эту новость при следующем запуске."})
                    log.info("Админ подключён к отчётам")
                else:
                    tg.request("sendMessage", {"chat_id": uid, "text":
                        "Этот бот публикует новости в канал. Подписывайтесь на канал 🙂"})
        if cb and state.get("admin_chat") and cb["from"]["id"] == state["admin_chat"]:
            rid = (cb.get("data") or "").removeprefix("pub:")
            r = state.get("rejected", {}).get(rid)
            if r and not r.get("approved"):
                r["approved"] = True
                log.info("Админ одобрил: %s", r["title"])
            tg.request("answerCallbackQuery", {"callback_query_id": cb["id"],
                                               "text": "Опубликую при следующем запуске"})


def publish_approved(state: dict, tg: "Telegram", ai, http) -> int:
    n = 0
    for rid, r in list(state.get("rejected", {}).items()):
        if not r.get("approved"):
            continue
        item = {"id": rid, "title": r["title"], "url": r["url"], "source": r["source"],
                "summary": r["summary"], "image": r["image"], "ts": r["ts"], "filter": "all"}
        a = r.get("a") or {}
        if not (a.get("title") and a.get("summary")):
            a = (ai_analyze(ai, item, fetch_article(http, r["url"])[0]) if ai else None) or {}
            if not (a.get("title") and a.get("summary")) or a.get("_fallback"):
                a = fallback_analysis(item)
        if tg.post(build_post(item, a), r["image"], link=r["url"]):
            n += 1
            remember(state, (a.get("product_key") or "").lower(), r["title"])
            tg.request("sendMessage", {"chat_id": state["admin_chat"], "disable_notification": True,
                                       "text": f"✅ Опубликовал: {a.get('title') or r['title']}"})
            archive(item, "опубликовано", "одобрено вами", a)
        del state["rejected"][rid]
        time.sleep(POST_DELAY_SEC)
    return n


def send_review(state: dict, tg: "Telegram") -> None:
    """Одно тихое сообщение админу: что отсеяно в этом запуске, с кнопками «опубликовать»."""
    now = time.time()
    rej = state.get("rejected", {})
    for rid in [k for k, v in rej.items() if now - v["at"] > REVIEW_KEEP_DAYS * 86400]:
        del rej[rid]
    chat = state.get("admin_chat")
    fresh = [r for r in rej.values() if not r["reported"]]
    if not chat or not fresh:
        return
    e = html.escape
    for start in range(0, len(fresh), 12):
        chunk = fresh[start:start + 12]
        lines = ["🗂 <b>Отсеял в этом запуске</b> — нажмите номер, чтобы опубликовать:", ""]
        buttons = []
        for n, r in enumerate(chunk, start + 1):
            title = (r.get("a") or {}).get("title") or r["title"]
            lines.append(f'{n}. <a href="{e(r["url"], quote=True)}">{e(title[:90])}</a>'
                         f' — <i>{e(r["reason"])}</i> ({e(r["source"])})')
            buttons.append({"text": str(n), "callback_data": f"pub:{r['id']}"})
        keyboard = [buttons[i:i + 6] for i in range(0, len(buttons), 6)]
        sent = tg.request("sendMessage", {
            "chat_id": chat, "text": "\n".join(lines), "parse_mode": "HTML",
            "disable_web_page_preview": True, "disable_notification": True,
            "reply_markup": {"inline_keyboard": keyboard}})
        if sent:
            for r in chunk:
                r["reported"] = True


# ----------------------------------------------------------------------------- main loop

def run_once(dry_run: bool = False, force: bool = False, test: int = 0) -> None:
    """test=N — тестовый прогон: опубликовать N самых свежих новостей и подборку скидок,
    даже если они уже были помечены как просмотренные (расписание это не сбивает)."""
    global DRY_RUN
    DRY_RUN = dry_run
    force = force or dry_run or bool(test)
    cfg = yaml.safe_load(SOURCES_FILE.read_text("utf-8"))
    state = load_state()
    http = httpx.Client(timeout=20, follow_redirects=True,
                        headers={"User-Agent": USER_AGENT, "Accept-Language": "en"})

    items: list[dict] = []
    known = set(state.get("sources", []))
    first_time = not state.get("bootstrapped")
    now = time.time()
    for src in cfg["sources"]:
        got = fetch_feed(http, src, state.setdefault("feed_cache", {}))
        items += got
        # Новый источник в sources.yaml: молча запоминаем его текущие записи,
        # чтобы он не вывалил в канал всё, что вышло за последние сутки
        if got and src["name"] not in known:
            if not first_time:
                for i in got:
                    state["seen"][i["id"]] = now
                log.info("Новый источник %s: запомнил %d записей без публикации", src["name"], len(got))
            known.add(src["name"])
    state["sources"] = sorted(known)

    fresh = [i for i in items
             if (test or i["id"] not in state["seen"]) and now - i["ts"] < MAX_AGE_HOURS * 3600]

    # Первый запуск: запоминаем всё, что уже есть, чтобы не вывалить в канал сотню старых постов
    if not state.get("bootstrapped") and not force:
        for i in items:
            state["seen"][i["id"]] = now
        state["bootstrapped"] = True
        save_state(state)
        log.info("Первый запуск: запомнил %d текущих новостей. Публикация начнётся со следующих.", len(items))
        return

    state.setdefault("deals", [])
    state.setdefault("last_digest", "")
    candidates, test_deals = [], []
    for i in fresh:
        kind = classify(i, cfg.get("keywords", []), cfg.get("blocklist", []))
        if kind == "news":
            candidates.append(i)
            continue
        if kind == "deal":
            if test:
                test_deals.append(i)
            else:
                add_deal(state, i)
                archive(i, "в «Скидки дня»")
        elif not test:
            archive(i, "отсеяно фильтром слов")
        state["seen"][i["id"]] = now
    if test:   # для теста — самые свежие
        candidates.sort(key=lambda i: i["ts"], reverse=True)
    else:
        candidates.sort(key=lambda i: i["ts"])      # публикуем в хронологическом порядке
    log.info("Новых записей: %d, после фильтра: %d", len(fresh), len(candidates))

    ai = None
    if ANTHROPIC_KEY:
        import anthropic
        ai = anthropic.Anthropic(api_key=ANTHROPIC_KEY)
    else:
        log.info("ANTHROPIC_API_KEY не задан — посты будут без пересказа на русском")

    tg = Telegram(TELEGRAM_TOKEN, TELEGRAM_CHANNEL, dry_run)
    if VK_TOKEN and VK_GROUP_ID:
        tg.mirrors.append(VK(VK_TOKEN, VK_GROUP_ID, dry_run))
    process_updates(state, tg)
    approved_posted = publish_approved(state, tg, ai, http) if not test else 0
    if test:
        if test_deals:
            deals = sorted(test_deals, key=lambda d: d["ts"], reverse=True)[:12]
            deals = [{**d, "summary": d["summary"][:400]} for d in deals]
            lines = digest_lines(ai, deals)
            if lines:
                tg.post(build_digest(lines, datetime.now(ZoneInfo(TIMEZONE))), None, preview=False)
    else:
        maybe_post_digest(state, tg, ai)  # утром подборка скидок выходит первым постом
    posted = ai_calls = 0
    limit = test or MAX_POSTS_PER_RUN

    # 1. Разбираем новости
    ready = []          # (item, analysis, image, key)
    for item in candidates:
        if ai and ai_calls >= MAX_AI_CALLS_PER_RUN:
            break  # остальное останется на следующий запуск
        if is_duplicate(state, "", item["title"]):
            log.info("Дубль: %s", item["title"])
            if not test:
                archive(item, "повтор")
            state["seen"][item["id"]] = now
            continue

        article_text, og_image = fetch_article(http, item["url"])
        if ai:
            ai_calls += 1
            a = ai_analyze(ai, item, article_text)
            if a is None:
                continue  # временная ошибка — попробуем в следующий раз
            if a.get("_fallback"):
                a = fallback_analysis(item)
        else:
            a = fallback_analysis(item)

        state["seen"][item["id"]] = now
        if not a.get("relevant"):
            log.info("Не по теме [%s]: %s", item["source"], item["title"])
            if not test:
                archive(item, "отсеяно ИИ", a.get("reason") or "не по теме", a)
            if not test:
                remember_rejected(state, item, a, a.get("reason") or "не по теме",
                                  og_image or item["image"])
            continue
        if a.get("kind") == "deal" and DEALS_MODE != "posts" and not item.get("flash"):
            if DEALS_MODE == "digest":
                add_deal(state, item)
            log.info("Скидка, в подборку: %s", item["title"])
            if not test:
                archive(item, "в «Скидки дня»", "", a)
            continue
        key = (a.get("product_key") or "").strip().lower()
        if is_duplicate(state, key, item["title"]) or any(key and key == r[3] for r in ready):
            log.info("Дубль (%s): %s", key, item["title"])
            if not test:
                archive(item, "повтор", "", a)
            continue
        ready.append((item, a, og_image or item["image"], key))

    # 2. Отбор: железо — всё, софт — только самое интересное и не больше лимита
    def importance(r):
        try:
            return int(r[1].get("importance", 3))
        except (TypeError, ValueError):
            return 3
    today = datetime.now(ZoneInfo(TIMEZONE)).date().isoformat()
    day = state.get("soft_day", {})
    soft_today = day.get("count", 0) if day.get("date") == today else 0
    hard = [r for r in ready if r[1].get("category") != "software" or r[0].get("flash")]
    soft = [r for r in ready if r not in hard]
    soft.sort(key=importance, reverse=True)
    quota = max(0, min(SOFT_POSTS_PER_RUN, SOFT_POSTS_PER_DAY - soft_today))
    chosen_soft = []
    brands_today = {b for b, d in state.get("soft_brands", {}).items() if d == today}
    for r in soft:
        brand = (r[1].get("brand") or "").strip().lower()
        if brand and brand in brands_today and importance(r) < 5:
            log.info("Софт, этот разработчик уже был сегодня: %s", r[0]["title"])
            if not test:
                remember_rejected(state, r[0], r[1], "разработчик уже был сегодня", r[2])
                archive(r[0], "отсеяно", "разработчик уже был сегодня", r[1])
            continue
        if importance(r) < SOFT_MIN_IMPORTANCE:
            log.info("Софт, неважно (%s/5): %s", importance(r), r[0]["title"])
            if not test:
                archive(r[0], "отсеяно", f"софт, важность {importance(r)}/5", r[1])
            if not test:
                remember_rejected(state, r[0], r[1], f"софт, важность {importance(r)}/5", r[2])
        elif len(chosen_soft) >= quota:
            log.info("Софт, лимит на сегодня/запуск: %s", r[0]["title"])
            if not test:
                archive(r[0], "отсеяно", "софт, лимит постов", r[1])
            if not test:
                remember_rejected(state, r[0], r[1], "софт, лимит постов", r[2])
        else:
            chosen_soft.append(r)
            if brand:
                brands_today.add(brand)
                state.setdefault("soft_brands", {})[brand] = today
    queue = (hard + chosen_soft)[:limit]
    for r in (hard + chosen_soft)[limit:]:          # не влезло — попробуем в следующий раз
        state["seen"].pop(r[0]["id"], None)
    queue.sort(key=lambda r: r[0]["ts"], reverse=bool(test))

    # 3. Публикуем
    for item, a, image, key in queue:
        text = build_post(item, a)
        if tg.post(text, image, link=item["url"]):
            posted += 1
            remember(state, key, item["title"])
            if (item, a, image, key) in chosen_soft:
                soft_today += 1
                state["soft_day"] = {"date": today, "count": soft_today}
            log.info("Опубликовано [%s]: %s", item["source"], a["title"])
            if not test:
                archive(item, "опубликовано", "", a)
            save_state(state)
            time.sleep(0 if dry_run else POST_DELAY_SEC)

    if not test:
        send_review(state, tg)
    record_usage(state, posted + approved_posted)
    flush_archive()
    if not test:
        send_daily_stats(state, tg)
    save_state(state)
    log.info("Готово: опубликовано %d (+%d одобренных вами)", posted, approved_posted)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dry-run", action="store_true", help="не публиковать, а печатать посты")
    ap.add_argument("--loop", type=int, metavar="SEC", help="работать постоянно с этим интервалом")
    ap.add_argument("--no-bootstrap", action="store_true",
                    help="при первом запуске сразу публиковать свежие новости")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()

    logging.basicConfig(level=logging.DEBUG if args.verbose else logging.INFO,
                        format="%(asctime)s %(levelname)s %(message)s", datefmt="%H:%M:%S")
    logging.getLogger("httpx").setLevel(logging.WARNING)

    if not args.dry_run and not (TELEGRAM_TOKEN and TELEGRAM_CHANNEL):
        sys.exit("Задайте TELEGRAM_BOT_TOKEN и TELEGRAM_CHANNEL (или запустите с --dry-run)")

    while True:
        try:
            run_once(dry_run=args.dry_run, force=args.no_bootstrap,
                     test=int(os.getenv("TEST_POSTS", "0") or 0))
        except Exception:  # noqa: BLE001
            log.exception("Сбой прохода")
        if not args.loop:
            break
        time.sleep(args.loop)


if __name__ == "__main__":
    main()
