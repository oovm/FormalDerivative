import { defineConfig } from "@vmz/vmz";
import katex from "@vmz/plugin-katex";

export default defineConfig({
    application: { id: "formal-derivative-homepage" },
    plugins: [katex()],
    engines: { math: "katex" },
    delivery: {
        default: "web",
        profiles: {
            web: { host: "browser", assembly: "web-static", name: "cdn" },
        },
    },
});
