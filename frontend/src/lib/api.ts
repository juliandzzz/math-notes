import type {
  BlueprintData,
  Health,
  LeanDeclResponse,
  LeanLabelResponse,
  LeanModuleData,
  LeanModulesResponse,
  LeanRegionResponse,
  LeanTacticsResponse,
  Manifest,
  PagePayload,
  RefPreview,
  SearchResponse,
} from "./types";

const API_BASE: string = import.meta.env.VITE_API_BASE ?? "";

export class ApiError extends Error {
  readonly status: number;

  constructor(message: string, status: number) {
    super(message);
    this.name = "ApiError";
    this.status = status;
  }
}

async function request(path: string, accept: string, signal?: AbortSignal): Promise<Response> {
  let response: Response;
  try {
    response = await fetch(`${API_BASE}${path}`, {
      headers: { Accept: accept },
      signal,
    });
  } catch (error) {
    if (error instanceof DOMException && error.name === "AbortError") throw error;
    throw new ApiError("The server could not be reached.", 0);
  }
  if (!response.ok) {
    let detail = "";
    try {
      const body: unknown = await response.json();
      if (body && typeof body === "object" && "message" in body) {
        const message = (body as { message?: unknown }).message;
        if (typeof message === "string") detail = message;
      }
    } catch {
      // A non-JSON error body is expected for some 404s.
    }
    throw new ApiError(detail || `Request failed with status ${response.status}.`, response.status);
  }
  return response;
}

async function getJson<T>(path: string, signal?: AbortSignal): Promise<T> {
  const response = await request(path, "application/json", signal);
  return (await response.json()) as T;
}

// The article body ships as `text/html`: the browser parses it natively instead of
// unescaping a large JSON string.
async function getText(path: string, signal?: AbortSignal): Promise<string> {
  const response = await request(path, "text/html", signal);
  return await response.text();
}

function encodePathSegments(value: string): string {
  return value
    .split("/")
    .map((segment) => encodeURIComponent(segment))
    .join("/");
}

let manifestPromise: Promise<Manifest> | null = null;

export const api = {
  health(signal?: AbortSignal): Promise<Health> {
    return getJson<Health>("/api/health", signal);
  },

  manifest(signal?: AbortSignal): Promise<Manifest> {
    return getJson<Manifest>("/api/manifest", signal);
  },

  async page(slug: string, signal?: AbortSignal): Promise<PagePayload> {
    const path = encodePathSegments(slug);
    const [meta, html] = await Promise.all([
      getJson<PagePayload>(`/api/page/${path}`, signal),
      getText(`/api/page-html/${path}`, signal),
    ]);
    return { ...meta, html };
  },

  ref(label: string, signal?: AbortSignal): Promise<RefPreview> {
    return getJson<RefPreview>(`/api/ref/${encodeURIComponent(label)}`, signal);
  },

  search(
    params: { q: string; kind?: string; part?: string; status?: string; limit?: number },
    signal?: AbortSignal,
  ): Promise<SearchResponse> {
    const query = new URLSearchParams();
    query.set("q", params.q);
    if (params.kind) query.set("kind", params.kind);
    if (params.part) query.set("part", params.part);
    if (params.status) query.set("status", params.status);
    query.set("limit", String(params.limit ?? 30));
    return getJson<SearchResponse>(`/api/search?${query.toString()}`, signal);
  },

  leanModules(signal?: AbortSignal): Promise<LeanModulesResponse> {
    return getJson<LeanModulesResponse>("/api/lean/modules", signal);
  },

  leanModule(module: string, signal?: AbortSignal): Promise<LeanModuleData> {
    return getJson<LeanModuleData>(`/api/lean/module/${encodeURIComponent(module)}`, signal);
  },

  leanTactics(module: string, signal?: AbortSignal): Promise<LeanTacticsResponse> {
    return getJson<LeanTacticsResponse>(
      `/api/lean/module/${encodeURIComponent(module)}/tactics`,
      signal,
    );
  },

  leanDecl(name: string, signal?: AbortSignal): Promise<LeanDeclResponse> {
    return getJson<LeanDeclResponse>(`/api/lean/decl/${encodeURIComponent(name)}`, signal);
  },

  leanLabel(label: string, signal?: AbortSignal): Promise<LeanLabelResponse> {
    return getJson<LeanLabelResponse>(`/api/lean/label/${encodeURIComponent(label)}`, signal);
  },

  leanRegion(path: string, region: string, signal?: AbortSignal): Promise<LeanRegionResponse> {
    const query = new URLSearchParams({ path, region });
    return getJson<LeanRegionResponse>(`/api/lean/region?${query.toString()}`, signal);
  },

  blueprint(part: string, signal?: AbortSignal): Promise<BlueprintData> {
    return getJson<BlueprintData>(`/api/blueprint?part=${encodeURIComponent(part)}`, signal);
  },
};

/** Keep the build-time MathJax/Typst stylesheet synchronized with `manifest.build_id`. */
function ensureTypstStylesheet(buildId: string): void {
  if (typeof document === "undefined" || !buildId) return;
  const targetHref = `${API_BASE}/typst.css?v=${encodeURIComponent(buildId)}`;
  const existing = Array.from(
    document.head.querySelectorAll<HTMLLinkElement>('link[rel="stylesheet"][href*="/typst.css"]'),
  );
  const matched = existing.find((link) => link.getAttribute("href") === targetHref);
  if (matched) {
    let loaded = false;
    try {
      loaded = Boolean(matched.sheet && matched.sheet.cssRules.length > 0);
    } catch {
      loaded = Boolean(matched.sheet);
    }
    if (loaded) return;
  }
  const next = document.createElement("link");
  next.rel = "stylesheet";
  next.href = targetHref;
  next.addEventListener(
    "load",
    () => {
      for (const old of existing) {
        if (old !== next) old.remove();
      }
    },
    { once: true },
  );
  document.head.append(next);
}

export function loadManifest(): Promise<Manifest> {
  manifestPromise ??= api
    .manifest()
    .then((manifest) => {
      ensureTypstStylesheet(manifest.build_id);
      return manifest;
    })
    .catch((error: unknown) => {
      manifestPromise = null;
      throw error;
    });
  return manifestPromise;
}

const REF_CACHE_LIMIT = 300;
const refCache = new Map<string, Promise<RefPreview>>();

export function loadRef(label: string): Promise<RefPreview> {
  let promise = refCache.get(label);
  if (!promise) {
    promise = api.ref(label).catch((error: unknown) => {
      refCache.delete(label);
      throw error;
    });
    refCache.set(label, promise);
    if (refCache.size > REF_CACHE_LIMIT) {
      const oldest = refCache.keys().next();
      if (!oldest.done) refCache.delete(oldest.value);
    }
  }
  return promise;
}

export function prefetchRef(label: string): void {
  void loadRef(label).catch(() => undefined);
}
