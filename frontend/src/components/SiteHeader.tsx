import { Braces, PanelLeft, Search, Type } from "lucide-react";
import { Link, type Route } from "../lib/router";
import { ThemeMenu } from "./ThemeMenu";

const BOOK_LINK = { to: "/", label: "Contents", match: ["home"] } as const;
const NAV = [
  BOOK_LINK,
  { to: "/lean", label: "Lean", match: ["lean", "lean-module"] },
  { to: "/blueprint", label: "Blueprint", match: ["blueprint"] },
] as const;

const SEARCH_SHORTCUT = /Mac|iPhone|iPad/.test(navigator.userAgent) ? "⌘K" : "Ctrl K";

type ReaderChrome = {
  navOpen: boolean;
  onToggleNav: () => void;
  leanOpen: boolean;
  onToggleLean: () => void;
  onOpenSettings: () => void;
};

export function SiteHeader({
  route,
  onOpenSearch,
  reader,
}: {
  route: Route;
  onOpenSearch: () => void;
  reader?: ReaderChrome;
}) {
  return (
    <header className="site-header" data-reader={reader ? "true" : undefined}>
      <div className="site-header-inner">
        {reader ? (
          <button
            type="button"
            className="icon-button"
            onClick={reader.onToggleNav}
            aria-pressed={reader.navOpen}
            aria-label="Chapter navigation"
            title="Chapter navigation"
          >
            <PanelLeft aria-hidden size={17} />
          </button>
        ) : null}
        <nav aria-label="Primary" className="site-nav">
          {(reader ? [BOOK_LINK] : NAV).map((item) => (
            <Link
              key={item.to}
              to={item.to}
              className="nav-link"
              aria-current={
                (item.match as readonly string[]).includes(route.name) ? "page" : undefined
              }
            >
              {item.label}
            </Link>
          ))}
        </nav>
        <div className="header-actions">
          <button
            type="button"
            className="header-tool search-trigger"
            onClick={onOpenSearch}
            aria-label="Search the book"
            aria-keyshortcuts="Meta+K Control+K"
            title={`Search the book (${SEARCH_SHORTCUT})`}
          >
            <Search aria-hidden size={16} />
            <span className="search-trigger-label" aria-hidden="true">
              Search
            </span>
            <kbd className="header-shortcut">{SEARCH_SHORTCUT}</kbd>
          </button>
          {reader ? (
            <>
              <button
                type="button"
                className="icon-button"
                onClick={reader.onOpenSettings}
                aria-label="Reading settings"
                title="Reading settings"
              >
                <Type aria-hidden size={16} />
              </button>
              <button
                type="button"
                className="header-tool"
                onClick={reader.onToggleLean}
                aria-pressed={reader.leanOpen}
                aria-label="Lean source panel"
                title="Lean source panel"
              >
                <Braces aria-hidden size={16} />
                Lean
              </button>
            </>
          ) : (
            <ThemeMenu />
          )}
        </div>
      </div>
    </header>
  );
}
