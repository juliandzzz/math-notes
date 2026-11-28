import {
  type AnchorHTMLAttributes,
  createContext,
  type ReactNode,
  useCallback,
  useContext,
  useEffect,
  useMemo,
  useRef,
  useState,
} from "react";
import { prefetchRoute } from "./prefetch";
import { safeDecode } from "./utils";

export type Route =
  | { name: "home" }
  | { name: "read"; slug: string }
  | { name: "blueprint" }
  | { name: "lean" }
  | { name: "lean-module"; module: string }
  | { name: "not-found"; path: string };

export interface LocationState {
  pathname: string;
  search: string;
  hash: string;
  navId: number;
  kind: "initial" | "push" | "replace" | "pop";
}

export function parseRoute(pathname: string): Route {
  const path = pathname.length > 1 ? pathname.replace(/\/+$/, "") : pathname;
  if (path === "/" || path === "") return { name: "home" };
  if (path === "/blueprint") return { name: "blueprint" };
  if (path === "/lean") return { name: "lean" };
  if (path.startsWith("/lean/")) {
    const module = safeDecode(path.slice("/lean/".length));
    if (module) return { name: "lean-module", module };
  }
  if (path.startsWith("/read/")) {
    const slug = safeDecode(path.slice("/read/".length));
    if (slug) return { name: "read", slug };
  }
  return { name: "not-found", path };
}

function readLocation(kind: LocationState["kind"], navId: number): LocationState {
  return {
    pathname: window.location.pathname,
    search: window.location.search,
    hash: window.location.hash,
    navId,
    kind,
  };
}

interface RouterValue {
  location: LocationState;
  route: Route;
  navigate: (to: string, options?: { replace?: boolean }) => void;
}

const RouterContext = createContext<RouterValue | null>(null);

export function RouterProvider({ children }: { children: ReactNode }) {
  const navId = useRef(0);
  const [location, setLocation] = useState(() => readLocation("initial", 0));

  useEffect(() => {
    const onPop = () => setLocation(readLocation("pop", ++navId.current));
    window.addEventListener("popstate", onPop);
    window.addEventListener("hashchange", onPop);
    return () => {
      window.removeEventListener("popstate", onPop);
      window.removeEventListener("hashchange", onPop);
    };
  }, []);

  const navigate = useCallback((to: string, options?: { replace?: boolean }) => {
    const url = new URL(to, window.location.origin);
    if (url.origin !== window.location.origin) {
      window.location.assign(url.href);
      return;
    }
    const target = `${url.pathname}${url.search}${url.hash}`;
    const current = `${window.location.pathname}${window.location.search}${window.location.hash}`;
    const kind: LocationState["kind"] = options?.replace ? "replace" : "push";
    if (target !== current) {
      if (kind === "replace") window.history.replaceState({ math: true }, "", target);
      else window.history.pushState({ math: true }, "", target);
    }
    setLocation(readLocation(kind, ++navId.current));
  }, []);

  const route = useMemo(() => parseRoute(location.pathname), [location.pathname]);
  const value = useMemo(() => ({ location, route, navigate }), [location, route, navigate]);

  return <RouterContext.Provider value={value}>{children}</RouterContext.Provider>;
}

export function useRouter(): RouterValue {
  const value = useContext(RouterContext);
  if (!value) throw new Error("useRouter must be used inside RouterProvider");
  return value;
}

export function useNavigate(): RouterValue["navigate"] {
  return useRouter().navigate;
}

export function useQueryParam(name: string): string | null {
  const { location } = useRouter();
  return useMemo(() => {
    const params = new URLSearchParams(location.search);
    return params.get(name);
  }, [location.search, name]);
}

interface LinkProps extends AnchorHTMLAttributes<HTMLAnchorElement> {
  to: string;
  replace?: boolean;
}

export function Link({ to, replace, onClick, onPointerEnter, onFocus, ...rest }: LinkProps) {
  const navigate = useNavigate();
  return (
    <a
      href={to}
      onPointerEnter={(event) => {
        prefetchRoute(to);
        onPointerEnter?.(event);
      }}
      onFocus={(event) => {
        prefetchRoute(to);
        onFocus?.(event);
      }}
      onClick={(event) => {
        onClick?.(event);
        if (event.defaultPrevented) return;
        if (event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey)
          return;
        event.preventDefault();
        navigate(to, { replace });
      }}
      {...rest}
    />
  );
}

/** True for same-origin, non-asset links that the SPA can render in place. */
export function isAppHref(href: string): boolean {
  if (!href || href.startsWith("#")) return false;
  if (/^(mailto:|tel:|javascript:)/i.test(href)) return false;
  try {
    const url = new URL(href, window.location.origin);
    if (url.origin !== window.location.origin) return false;
    if (url.pathname.startsWith("/api/")) return false;
    if (url.pathname.startsWith("/assets/")) return false;
    if (url.pathname.startsWith("/downloads/")) return false;
    if (url.pathname.startsWith("/static/")) return false;
    return true;
  } catch {
    return false;
  }
}

export function hrefToAppPath(anchor: HTMLAnchorElement): string {
  const url = new URL(anchor.href, window.location.origin);
  return `${url.pathname}${url.search}${url.hash}`;
}

export function scrollToAnchor(hash: string, scope?: HTMLElement | null): boolean {
  const id = safeDecode(hash.replace(/^#/, ""));
  if (!id) return false;
  const root: ParentNode = scope ?? document;
  const element = root.querySelector<HTMLElement>(`#${CSS.escape(id)}`);
  if (!element) return false;
  element.scrollIntoView({ block: "start", behavior: "auto" });
  return true;
}
