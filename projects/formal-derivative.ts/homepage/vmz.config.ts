import { defineConfig } from "@vmz/vmz";

export default defineConfig({
    application: { id: "formal-derivative-homepage" },
    delivery: {
        default: "web",
        profiles: {
            web: { host: "browser", assembly: "web-static", name: "cdn" },
        },
    },
});
