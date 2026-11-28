import babel from "@rolldown/plugin-babel";
import tailwindcss from "@tailwindcss/vite";
import react, { reactCompilerPreset } from "@vitejs/plugin-react";
import { defineConfig } from "vite";

const API_TARGET = "http://127.0.0.1:4100";

/**
 * The Axum server owns the data plane; Vite proxies it during development and
 * preview. Bundled assets live under /static so they never collide with the
 * server's /assets/diagrams route.
 */
export default defineConfig({
  base: "/",
  plugins: [react(), babel({ presets: [reactCompilerPreset()] }), tailwindcss()],
  server: {
    port: 5173,
    strictPort: false,
    proxy: {
      "/api": { target: API_TARGET, changeOrigin: true },
      "/assets/diagrams": { target: API_TARGET, changeOrigin: true },
      "/downloads": { target: API_TARGET, changeOrigin: true },
      "/typst.css": { target: API_TARGET, changeOrigin: true },
    },
  },
  preview: {
    port: 4173,
    proxy: {
      "/api": { target: API_TARGET, changeOrigin: true },
      "/assets/diagrams": { target: API_TARGET, changeOrigin: true },
      "/downloads": { target: API_TARGET, changeOrigin: true },
      "/typst.css": { target: API_TARGET, changeOrigin: true },
    },
  },
  build: {
    target: "es2022",
    assetsDir: "static",
    sourcemap: false,
    cssCodeSplit: true,
  },
});
