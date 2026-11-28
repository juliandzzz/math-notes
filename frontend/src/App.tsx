import { Component, lazy, type ReactNode, Suspense, useEffect, useState } from "react";
import { InspectorProvider, useInspector } from "./components/lean/InspectorContext";
import { SiteHeader } from "./components/SiteHeader";
import { useLatch, useMediaQuery } from "./lib/hooks";
import { loadBlueprintPage, loadLeanModulePage, loadLeanPage } from "./lib/prefetch";
import { RouterProvider, useRouter } from "./lib/router";
import { storage } from "./lib/storage";
import { safeDecode } from "./lib/utils";
import { HomePage } from "./pages/HomePage";
import { NotFoundPage } from "./pages/NotFoundPage";
import { ReadPage } from "./pages/ReadPage";

// The graph, the Lean workbench and the search dialog pull in code that a first visit to the
// reading view never runs, so they are split out of the first bundle.
const BlueprintPage = lazy(() =>
  loadBlueprintPage().then((module) => ({ default: module.BlueprintPage })),
);
const LeanPage = lazy(() => loadLeanPage().then((module) => ({ default: module.LeanPage })));
const LeanModulePage = lazy(() =>
  loadLeanModulePage().then((module) => ({ default: module.LeanModulePage })),
);
const CommandSearch = lazy(() =>
  import("./components/CommandSearch").then((module) => ({ default: module.CommandSearch })),
);

function PageFallback() {
  return (
    <div className="state-block min-h-[40vh]" role="status" aria-live="polite">
      <p className="text-sm text-ink-muted">Loading…</p>
    </div>
  );
}

class AppErrorBoundary extends Component<{ children: ReactNode }, { error: Error | null }> {
  state: { error: Error | null } = { error: null };

  static getDerivedStateFromError(error: Error) {
    return { error };
  }

  render() {
    if (this.state.error) {
      return (
        <div className="state-block min-h-dvh">
          <h1 className="font-serif text-2xl font-semibold">The reader hit an unexpected error</h1>
          <p className="max-w-xl text-sm leading-relaxed text-ink-muted">
            {this.state.error.message}
          </p>
          <button
            type="button"
            className="btn btn-primary"
            onClick={() => window.location.reload()}
          >
            Reload the page
          </button>
        </div>
      );
    }
    return this.props.children;
  }
}

function AppShell() {
  const { route, location } = useRouter();
  const inspector = useInspector();
  const [searchOpen, setSearchOpen] = useState(false);
  const isDesktop = useMediaQuery("(min-width: 64rem)");
  const canCompareSideBySide = useMediaQuery("(min-width: 75rem)");
  const compareSideBySide = canCompareSideBySide && inspector.open;
  const outlineDocked = isDesktop && !compareSideBySide;
  const [navOpen, setNavOpen] = useState(() => storage.tocOpen());
  const [navDrawer, setNavDrawer] = useState(false);
  const [settingsOpen, setSettingsOpen] = useState(false);

  useEffect(() => {
    storage.setTocOpen(navOpen);
  }, [navOpen]);

  useEffect(() => {
    if (outlineDocked) setNavDrawer(false);
  }, [outlineDocked]);

  useEffect(() => {
    setNavDrawer(false);
    setSettingsOpen(false);
  }, [location.pathname]);

  useEffect(() => {
    const onKeyDown = (event: KeyboardEvent) => {
      if ((event.metaKey || event.ctrlKey) && event.key.toLowerCase() === "k") {
        event.preventDefault();
        setSearchOpen((value) => !value);
      }
    };
    window.addEventListener("keydown", onKeyDown);
    return () => window.removeEventListener("keydown", onKeyDown);
  }, []);

  useEffect(() => {
    if (route.name !== "read") window.scrollTo({ top: 0, left: 0, behavior: "instant" });
  }, [route.name, location.pathname]);

  useEffect(() => {
    if (location.kind === "pop" && route.name !== "read" && location.hash) {
      const element = document.querySelector<HTMLElement>(
        `#${CSS.escape(safeDecode(location.hash.slice(1)))}`,
      );
      element?.scrollIntoView({ block: "start" });
    }
  }, [location.kind, location.hash, location.navId, route.name]);

  const openSearch = () => setSearchOpen(true);
  const searchMounted = useLatch(searchOpen);
  const search = searchMounted ? (
    <Suspense fallback={null}>
      <CommandSearch open={searchOpen} onOpenChange={setSearchOpen} />
    </Suspense>
  ) : null;

  const toggleNav = () => {
    if (outlineDocked) setNavOpen((value) => !value);
    else setNavDrawer((value) => !value);
  };

  const toggleInspector = () => {
    if (inspector.open) inspector.close();
    else inspector.setOpen(true);
  };

  const isRead = route.name === "read";
  const readerChrome = isRead
    ? {
        navOpen: outlineDocked ? navOpen : navDrawer,
        onToggleNav: toggleNav,
        leanOpen: inspector.open,
        onToggleLean: toggleInspector,
        onOpenSettings: () => setSettingsOpen(true),
      }
    : undefined;

  let content: ReactNode;
  if (route.name === "home") content = <HomePage />;
  else if (route.name === "blueprint")
    content = (
      <Suspense fallback={<PageFallback />}>
        <BlueprintPage />
      </Suspense>
    );
  else if (route.name === "lean")
    content = (
      <Suspense fallback={<PageFallback />}>
        <LeanPage />
      </Suspense>
    );
  else if (route.name === "lean-module")
    content = (
      <Suspense fallback={<PageFallback />}>
        <LeanModulePage key={route.module} moduleName={route.module} />
      </Suspense>
    );
  else if (route.name === "read")
    content = (
      <ReadPage
        slug={route.slug}
        isDesktop={isDesktop}
        canCompareSideBySide={canCompareSideBySide}
        compareSideBySide={compareSideBySide}
        outlineDocked={outlineDocked}
        navOpen={navOpen}
        navDrawer={navDrawer}
        onCloseNavDrawer={() => setNavDrawer(false)}
        settingsOpen={settingsOpen}
        onCloseSettings={() => setSettingsOpen(false)}
      />
    );
  else content = <NotFoundPage />;

  return (
    <div className={isRead ? "reader-root" : "site-shell"}>
      <a className="skip-link" href="#main-content">
        {isRead ? "Skip to the chapter" : "Skip to content"}
      </a>
      <SiteHeader route={route} onOpenSearch={openSearch} reader={readerChrome} />
      {isRead ? (
        content
      ) : (
        <main id="main-content" className="flex-1">
          <div key={location.pathname}>{content}</div>
        </main>
      )}
      {search}
    </div>
  );
}

export default function App() {
  return (
    <AppErrorBoundary>
      <RouterProvider>
        <InspectorProvider>
          <AppShell />
        </InspectorProvider>
      </RouterProvider>
    </AppErrorBoundary>
  );
}
