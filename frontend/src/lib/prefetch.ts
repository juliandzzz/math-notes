import { api, loadManifest } from "./api";
import { prefetchQuery } from "./hooks";
import { parseRoute } from "./router";

export const loadBlueprintPage = () => import("../pages/BlueprintPage");
export const loadLeanPage = () => import("../pages/LeanPage");
export const loadLeanModulePage = () => import("../pages/LeanModulePage");

export function prefetchPage(slug: string): void {
  if (!slug) return;
  prefetchQuery(`page:${slug}`, (signal) => api.page(slug, signal));
}

export function prefetchRoute(to: string): void {
  if (!to || to.startsWith("#")) return;
  let pathname = to;
  try {
    const url = new URL(to, window.location.origin);
    if (url.origin !== window.location.origin) return;
    pathname = url.pathname;
  } catch {
    return;
  }
  const route = parseRoute(pathname);
  if (route.name === "read") {
    prefetchPage(route.slug);
    prefetchQuery("manifest", loadManifest);
  } else if (route.name === "home") {
    prefetchQuery("manifest", loadManifest);
  } else if (route.name === "lean") {
    void loadLeanPage();
    prefetchQuery("lean-modules", (signal) => api.leanModules(signal));
  } else if (route.name === "lean-module") {
    void loadLeanModulePage();
    prefetchQuery(`lean-module:${route.module}`, (signal) => api.leanModule(route.module, signal));
  } else if (route.name === "blueprint") {
    void loadBlueprintPage();
    prefetchQuery("manifest", loadManifest);
  }
}
