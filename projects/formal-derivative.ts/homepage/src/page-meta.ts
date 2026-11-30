/** Bilingual page titles and metadata, shared by `<meta>` emission and live locale switches. */

export type PageTitleKey =
    | "home"
    | "overview"
    | "theory"
    | "universal"
    | "f1"
    | "instances"
    | "proofs"
    | "build"
    | "status";

const TITLES: Record<PageTitleKey, { zh: string; en: string }> = {
    home: {
        zh: "形式导数 · 乘法结构上的广义对数映射",
        en: "Formal Derivative · One homomorphism behind multiplicative derivatives",
    },
    overview: {
        zh: "概览 · 形式导数文档",
        en: "Overview · Formal Derivative docs",
    },
    theory: {
        zh: "理论基础 · 形式导数文档",
        en: "Foundations · Formal Derivative docs",
    },
    universal: {
        zh: "万有值域 · 形式导数文档",
        en: "Universal codomain · Formal Derivative docs",
    },
    f1: {
        zh: "一元域 · 形式导数文档",
        en: "The field with one element · Formal Derivative docs",
    },
    instances: {
        zh: "实例与对照 · 形式导数文档",
        en: "Instances · Formal Derivative docs",
    },
    proofs: {
        zh: "证明工程 · 形式导数文档",
        en: "Proof projects · Formal Derivative docs",
    },
    build: {
        zh: "构建与验证 · 形式导数文档",
        en: "Build and verify · Formal Derivative docs",
    },
    status: {
        zh: "验收边界 · 形式导数文档",
        en: "Acceptance · Formal Derivative docs",
    },
};

export function pageTitlePair(key: string) {
    return TITLES[key as PageTitleKey] || TITLES.home;
}

/** `static meta` entry: VMZ resolves this at emit time with the page locale. */
export function pageMeta(key: PageTitleKey, descriptionZh: string, descriptionEn: string) {
    return (ctx: { localeId?: string }) => {
        const english = typeof ctx?.localeId === "string" && ctx.localeId.indexOf("en") === 0;
        const title = pageTitlePair(key);
        return {
            title: english ? title.en : title.zh,
            description: english ? descriptionEn : descriptionZh,
        };
    };
}
