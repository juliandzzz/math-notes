import { Command } from "cmdk";
import { Braces, CornerDownLeft, FileText, Hash, LoaderCircle, Search, X } from "lucide-react";
import { useEffect, useId, useMemo, useRef, useState } from "react";
import { api } from "../lib/api";
import { useDebouncedValue, useNativeModal, useQuery } from "../lib/hooks";
import { useRouter } from "../lib/router";
import { sanitizeSnippet } from "../lib/sanitize";
import type { SearchHit, SearchHitType } from "../lib/types";
import { kindLabel } from "../lib/utils";
import { FormattedTitle } from "./FormattedTitle";
import { useInspector } from "./lean/InspectorContext";
import { StatusPill } from "./StatusPill";

type SearchTab = "all" | SearchHitType;

const TABS: { id: SearchTab; label: string }[] = [
  { id: "all", label: "All" },
  { id: "env", label: "Theorems & Defs" },
  { id: "page", label: "Chapters" },
  { id: "lean", label: "Lean" },
];

function HitIcon({ type }: { type: SearchHitType }) {
  if (type === "page") return <FileText aria-hidden size={13} />;
  if (type === "lean") return <Braces aria-hidden size={13} />;
  return <Hash aria-hidden size={13} />;
}

export function CommandSearch({
  open,
  onOpenChange,
}: {
  open: boolean;
  onOpenChange: (open: boolean) => void;
}) {
  const dismiss = () => onOpenChange(false);
  const { present, dialogProps } = useNativeModal(open, dismiss);
  const inputRef = useRef<HTMLInputElement>(null);
  const router = useRouter();
  const inspector = useInspector();
  const titleId = useId();
  const [query, setQuery] = useState("");
  const [tab, setTab] = useState<SearchTab>("all");
  const debounced = useDebouncedValue(query, 120);
  const trimmed = debounced.trim();
  const search = useQuery(
    `search:${trimmed}`,
    (signal) => api.search({ q: trimmed, limit: 40 }, signal),
    present && trimmed.length >= 2,
  );

  useEffect(() => {
    if (open) {
      setQuery("");
      setTab("all");
    }
  }, [open]);

  useEffect(() => {
    if (!open) return;
    const frame = requestAnimationFrame(() => inputRef.current?.focus());
    return () => cancelAnimationFrame(frame);
  }, [open]);

  const hits = useMemo(() => {
    const all = search.data?.hits ?? [];
    return tab === "all" ? all : all.filter((hit) => hit.hit_type === tab);
  }, [search.data, tab]);

  const fresh = search.data?.query === trimmed;
  const showLoading = trimmed.length >= 2 && (search.loading || !fresh);

  const select = (hit: SearchHit) => {
    dismiss();
    if (hit.lean_decl) inspector.openDecl(hit.lean_decl);
    if (hit.href) router.navigate(hit.href);
  };

  return (
    <dialog {...dialogProps} className="modal search-dialog" aria-labelledby={titleId}>
      <div className="search-shell">
        <div className="search-top">
          <h1 id={titleId}>Search the book</h1>
          <span className="text-[0.6875rem] text-ink-muted">
            results link to text, Lean, or both
          </span>
          <button
            type="button"
            className="icon-button search-close"
            onClick={dismiss}
            aria-label="Close search"
          >
            <X aria-hidden size={15} />
          </button>
        </div>

        <Command
          shouldFilter={false}
          loop
          label="Search theorems, definitions, chapters, and Lean declarations"
        >
          <div className="search-input-row">
            <Search aria-hidden size={16} className="flex-none text-ink-muted" />
            <Command.Input
              ref={inputRef}
              autoFocus
              value={query}
              onValueChange={setQuery}
              placeholder="Search definitions, theorems, chapters, Lean…"
              aria-label="Search query"
            />
            {showLoading ? (
              <LoaderCircle className="spinner flex-none text-accent" aria-hidden size={14} />
            ) : null}
            <kbd className="kbd">Esc</kbd>
          </div>

          <div className="search-tabs" role="tablist" aria-label="Result type">
            {TABS.map((item) => (
              <button
                key={item.id}
                type="button"
                role="tab"
                aria-selected={tab === item.id}
                aria-controls="search-results"
                className="search-tab"
                onClick={() => setTab(item.id)}
              >
                {item.label}
              </button>
            ))}
          </div>

          <Command.List id="search-results" className="search-list">
            {trimmed.length < 2 ? (
              <div className="search-state">
                <h2>Find a result, a chapter, or a proof</h2>
                <p>
                  Type at least two characters. Results keep their Lean status and jump straight to{" "}
                  <span className="font-mono">/read/…</span> or to a checked declaration.
                </p>
              </div>
            ) : showLoading ? (
              <div className="search-state" role="status">
                <LoaderCircle className="spinner mx-auto text-accent" aria-hidden size={18} />
                <p>Searching…</p>
              </div>
            ) : search.error ? (
              <div className="search-state" role="alert">
                <h2>Search is unavailable</h2>
                <p>{search.error.message}</p>
                <button type="button" className="btn" onClick={search.retry}>
                  Try again
                </button>
              </div>
            ) : hits.length === 0 ? (
              <div className="search-state">
                <h2>No results for “{trimmed}”</h2>
                <p>
                  Try a theorem name, a label such as <span className="font-mono">thm:…</span>, or a
                  Lean identifier such as{" "}
                  <span className="font-mono">Optimization.ConvexGeometry</span>.
                </p>
              </div>
            ) : (
              <Command.Group heading={`${hits.length} result${hits.length === 1 ? "" : "s"}`}>
                {hits.map((hit) => (
                  <Command.Item
                    key={hit.id}
                    value={hit.id}
                    className="search-result"
                    onSelect={() => select(hit)}
                  >
                    <div className="search-result-head">
                      <span className="search-result-icon">
                        <HitIcon type={hit.hit_type} />
                      </span>
                      <span className="search-result-title">
                        <FormattedTitle text={hit.title} />
                      </span>
                      <span className="search-result-kind">{kindLabel(hit.kind)}</span>
                      <span className="search-result-meta">
                        {hit.part_number ? (
                          <span className="chip">Part {hit.part_number}</span>
                        ) : null}
                        <StatusPill
                          status={hit.lean_status}
                          label={
                            hit.lean_status === "verified"
                              ? "Lean ✓"
                              : hit.lean_status === "stated"
                                ? "Stated"
                                : "Text"
                          }
                        />
                      </span>
                    </div>
                    {hit.subtitle ? <div className="search-result-sub">{hit.subtitle}</div> : null}
                    {hit.snippet ? (
                      <div
                        className="search-result-snippet"
                        // Sanitized: only text and <mark>/<em>/<strong>/<code> survive.
                        dangerouslySetInnerHTML={{
                          __html: sanitizeSnippet(hit.snippet, trimmed),
                        }}
                      />
                    ) : null}
                  </Command.Item>
                ))}
              </Command.Group>
            )}
          </Command.List>

          <div className="search-foot">
            <span>
              <kbd className="kbd">↑</kbd> <kbd className="kbd">↓</kbd> navigate
            </span>
            <span className="flex items-center gap-1">
              <kbd className="kbd">
                <CornerDownLeft aria-hidden size={9} />
              </kbd>
              open
            </span>
            <span className="ml-auto">{fresh && search.data ? `${hits.length} shown` : ""}</span>
          </div>
        </Command>
      </div>
    </dialog>
  );
}
