/**
 * Locale is client state, not a route.
 *
 * The selected locale lives in `localStorage["vmz.locale"]` and on
 * `html[data-locale]`; every page stays on the same URL. Message modules
 * generated from `locales/*` read the same key, so a state change plus a
 * re-render is all a language switch needs.
 */

export type LocaleId = "zh-hans" | "en-us";

export const LOCALE_STORAGE_KEY = "vmz.locale";
const LOCALE_EVENT = "formal-derivative:locale";
let titlePair: { zh: string; en: string } | null = null;

export function isLocale(value: string | null | undefined): value is LocaleId {
    return value === "zh-hans" || value === "en-us";
}

export function readLocale(): LocaleId {
    if (typeof document === "undefined" || typeof window === "undefined") {
        const hint = (globalThis as { __vmzLocaleIdHint?: string }).__vmzLocaleIdHint;
        return isLocale(hint) ? hint : "zh-hans";
    }
    try {
        const stored = window.localStorage.getItem(LOCALE_STORAGE_KEY);
        if (isLocale(stored)) return stored;
    } catch {
        /* storage disabled: fall back to the document attribute */
    }
    const attr = document.documentElement.getAttribute("data-locale");
    return isLocale(attr) ? attr : "zh-hans";
}

export function localeLang(id: LocaleId): string {
    return id === "en-us" ? "en" : "zh-CN";
}

export function applyLocale(id: LocaleId): void {
    if (typeof document === "undefined" || typeof window === "undefined" || !isLocale(id)) return;
    try {
        window.localStorage.setItem(LOCALE_STORAGE_KEY, id);
    } catch {
        /* private mode: keep the in-memory switch only */
    }
    document.documentElement.setAttribute("data-locale", id);
    document.documentElement.setAttribute("lang", localeLang(id));
    (globalThis as { __vmzLocaleIdHint?: string }).__vmzLocaleIdHint = id;
    applyTitle();
    window.dispatchEvent(new CustomEvent(LOCALE_EVENT, { detail: id }));
}

/** Bind the current page's bilingual title so a locale switch also updates the tab. */
export function bindPageTitle(pair: { zh: string; en: string }): void {
    titlePair = pair;
    applyTitle();
}

function applyTitle(): void {
    if (typeof document === "undefined" || !titlePair) return;
    document.title = readLocale() === "en-us" ? titlePair.en : titlePair.zh;
}

/** Observe both our own event and any document-level locale change. */
export function watchLocale(onChange: (id: LocaleId) => void): () => void {
    if (typeof document === "undefined" || typeof window === "undefined") return () => {};
    const el = document.documentElement;
    let last = el.getAttribute("data-locale") || "";
    const observer =
        typeof MutationObserver !== "undefined"
            ? new MutationObserver(() => {
                  const next = el.getAttribute("data-locale") || "";
                  if (next === last) return;
                  last = next;
                  if (isLocale(next)) onChange(next);
              })
            : null;
    observer?.observe(el, { attributes: true, attributeFilter: ["data-locale"] });
    const handler = (event: Event) => {
        const detail = (event as CustomEvent).detail;
        if (isLocale(detail)) onChange(detail);
    };
    if (typeof window !== "undefined") window.addEventListener(LOCALE_EVENT, handler);
    return () => {
        observer?.disconnect();
        if (typeof window !== "undefined") window.removeEventListener(LOCALE_EVENT, handler);
    };
}

export const SOURCE_HREF = "https://github.com/oovm/FormalDerivative";
