import { ArrowLeft, Braces, Check, Copy, ExternalLink, FileCode2, Search, X } from "lucide-react";
import { useEffect, useMemo, useRef, useState } from "react";
import { BookRefs } from "../components/lean/BookRefs";
import { Infoview } from "../components/lean/Infoview";
import { LeanCode } from "../components/lean/LeanCode";
import { ProgressStack } from "../components/ProgressStack";
import { ErrorBlock, LoadingBlock } from "../components/States";
import { StatusPill } from "../components/StatusPill";
import { api } from "../lib/api";
import { useDocumentTitle, useQuery } from "../lib/hooks";
import { preferredTacticState, tacticStateIndexForLine } from "../lib/mathml";
import { Link, useNavigate, useQueryParam } from "../lib/router";
import type { LeanTacticState } from "../lib/types";
import { formatCount, kindLabel, percent } from "../lib/utils";

function declHref(module: string, name: string): string {
  return `/lean/${encodeURIComponent(module)}?decl=${encodeURIComponent(name)}`;
}

function scrollCodeLine(
  container: HTMLElement | null,
  lineNumber: number,
  align: "start" | "center" = "start",
): void {
  if (!container) return;
  const line = container.querySelector<HTMLElement>(`[data-line="${lineNumber}"]`);
  if (!line) return;
  const cRect = container.getBoundingClientRect();
  const lRect = line.getBoundingClientRect();
  const offsetTop = lRect.top - cRect.top + container.scrollTop;
  const targetTop =
    align === "center" ? offsetTop - container.clientHeight / 2 + lRect.height / 2 : offsetTop - 2;
  container.scrollTop = Math.max(0, targetTop);
}

export function LeanModulePage({ moduleName }: { moduleName: string }) {
  const query = useQuery(`lean-module:${moduleName}`, (signal) =>
    api.leanModule(moduleName, signal),
  );
  const navigate = useNavigate();
  const declParam = useQueryParam("decl");
  const [selectedName, setSelectedName] = useState<string | null>(declParam);
  const [selectedLine, setSelectedLine] = useState<number | null>(null);
  const [filter, setFilter] = useState("");
  const [copied, setCopied] = useState(false);
  const codeScrollRef = useRef<HTMLDivElement>(null);
  const didInit = useRef(false);
  useDocumentTitle(query.data?.module ?? moduleName);

  const data = query.data;
  const selectedDecl = data?.decls.find((decl) => decl.name === selectedName) ?? null;
  const mergedTokens = useMemo(() => (data?.decls ?? []).flatMap((decl) => decl.tokens), [data]);
  // Goal snapshots are by far the largest part of a module (2 MB of a 3.5 MB file), so
  // they are fetched separately and only after the source view has painted.
  const [tacticsWanted, setTacticsWanted] = useState(false);
  const tacticsQuery = useQuery(
    `lean-tactics:${moduleName}`,
    (signal) => api.leanTactics(moduleName, signal),
    tacticsWanted,
  );
  const mergedStates = tacticsQuery.data?.states ?? [];

  useEffect(() => {
    const timer = window.setTimeout(() => setTacticsWanted(true), 600);
    return () => window.clearTimeout(timer);
  }, []);

  useEffect(() => {
    if (!data || didInit.current) return;
    didInit.current = true;
    const initial =
      declParam && data.decls.some((decl) => decl.name === declParam)
        ? declParam
        : (data.decls[0]?.name ?? null);
    setSelectedName(initial);
    const decl = data.decls.find((candidate) => candidate.name === initial);
    setSelectedLine(
      preferredTacticState(decl?.tactic_states ?? [])?.line ?? decl?.start_line ?? null,
    );
  }, [data, declParam]);

  useEffect(() => {
    if (!selectedName || !data) return;
    const url = new URL(window.location.href);
    url.searchParams.set("decl", selectedName);
    window.history.replaceState(window.history.state, "", `${url.pathname}${url.search}`);
  }, [selectedName, data]);

  useEffect(() => {
    if (!selectedName) return;
    const decl = data?.decls.find((candidate) => candidate.name === selectedName);
    if (!decl) return;
    const targetLine = preferredTacticState(decl.tactic_states)?.line ?? decl.start_line;
    setSelectedLine(targetLine);
    const container = codeScrollRef.current;
    scrollCodeLine(container, decl.start_line, "start");
    if (container) {
      const tacticEl = container.querySelector<HTMLElement>(`[data-line="${targetLine}"]`);
      if (tacticEl) {
        const cRect = container.getBoundingClientRect();
        const lRect = tacticEl.getBoundingClientRect();
        if (lRect.bottom > cRect.bottom - 12 || lRect.top < cRect.top + 8) {
          scrollCodeLine(container, targetLine, "center");
        }
      }
    }
  }, [selectedName, data]);

  const words = filter.trim().toLowerCase();
  const visibleDecls = useMemo(() => {
    if (!data) return [];
    if (!words) return data.decls;
    return data.decls.filter(
      (decl) =>
        decl.name.toLowerCase().includes(words) ||
        decl.short_name.toLowerCase().includes(words) ||
        decl.kind.toLowerCase().includes(words),
    );
  }, [data, words]);

  const stats = useMemo(() => {
    const decls = data?.decls ?? [];
    return {
      total: decls.length,
      verified: decls.filter((decl) => decl.status === "verified").length,
      stated: decls.filter((decl) => decl.status === "stated").length,
    };
  }, [data]);

  const loadTactics = () => setTacticsWanted(true);

  const tacticState: LeanTacticState | null = useMemo(() => {
    if (selectedLine === null) return null;
    const index = tacticStateIndexForLine(mergedStates, selectedLine);
    return index >= 0 ? mergedStates[index] : null;
  }, [selectedLine, mergedStates]);

  const copyModule = async () => {
    if (!data) return;
    try {
      await navigator.clipboard.writeText(data.source);
      setCopied(true);
      window.setTimeout(() => setCopied(false), 1600);
    } catch {
      setCopied(false);
    }
  };

  const openDecl = async (name: string) => {
    const local = data?.decls.find((decl) => decl.name === name);
    if (local) {
      setSelectedName(name);
      return;
    }
    try {
      const response = await api.leanDecl(name);
      navigate(declHref(response.decl.module, response.decl.name));
    } catch {
      // Tokens that cannot be resolved are still readable in place.
    }
  };

  if (query.loading && !data) {
    return (
      <div className="page-wrap">
        <LoadingBlock label="Loading module source…" />
      </div>
    );
  }

  if (query.error || !data) {
    return (
      <div className="page-wrap">
        <ErrorBlock
          title="Module unavailable"
          message={query.error?.message ?? "No module data was returned."}
          onRetry={query.retry}
        >
          <Link to="/lean" className="btn">
            <ArrowLeft aria-hidden size={13} />
            All modules
          </Link>
        </ErrorBlock>
      </div>
    );
  }

  return (
    <div className="page-wrap module-page-wrap page-enter">
      <nav
        aria-label="Breadcrumb"
        className="mb-2.5 flex items-center gap-1.5 text-[0.6875rem] text-ink-muted"
      >
        <Link to="/lean" className="hover:text-accent">
          Lean modules
        </Link>
        <span aria-hidden>/</span>
        <span className="font-mono text-ink-soft">{data.module}</span>
      </nav>

      <header className="flex flex-wrap items-start justify-between gap-3">
        <div className="min-w-0">
          <p className="eyebrow">
            <Braces aria-hidden size={13} />
            Lean 4 module
          </p>
          <h1 className="mt-1 break-all font-mono text-[clamp(1.15rem,2.4vw,1.6rem)] font-semibold tracking-tight">
            {data.module}
          </h1>
          <p className="mt-1 flex flex-wrap items-center gap-2 text-[0.7rem] text-ink-muted">
            <span className="flex items-center gap-1 font-mono">
              <FileCode2 aria-hidden size={12} />
              {data.file}
            </span>
            <span aria-hidden>·</span>
            <span>{formatCount(stats.total)} declarations</span>
            <span aria-hidden>·</span>
            <span className="text-ok">{stats.verified} verified</span>
            <span aria-hidden>·</span>
            <span className="text-warn">{stats.stated} stated</span>
          </p>
        </div>
        <div className="flex flex-wrap items-center gap-2">
          <button type="button" className="btn" onClick={() => void copyModule()}>
            {copied ? <Check aria-hidden size={13} /> : <Copy aria-hidden size={13} />}
            {copied ? "Copied" : "Copy module"}
          </button>
          <a
            className="btn"
            href={`https://live.lean-lang.org/#code=${encodeURIComponent(data.source)}`}
            target="_blank"
            rel="noreferrer noopener"
          >
            <ExternalLink aria-hidden size={13} />
            Open in Lean 4 Web
          </a>
          <Link to="/lean" className="btn">
            <ArrowLeft aria-hidden size={13} />
            All modules
          </Link>
        </div>
      </header>

      <section className="card mt-3 p-3" aria-label="Module coverage">
        <div className="flex flex-wrap items-center justify-between gap-2 text-[0.6875rem] text-ink-muted">
          <span>
            {stats.total > 0
              ? `${percent(stats.verified, stats.total)}% verified`
              : "No declarations"}
          </span>
          <span>
            {stats.verified} / {stats.total}
          </span>
        </div>
        <ProgressStack
          verified={stats.verified}
          stated={stats.stated}
          informal={Math.max(0, stats.total - stats.verified - stats.stated)}
          className="mt-2 h-1.5"
        />
      </section>

      <div className="module-layout mt-3.5">
        <aside className="module-sidebar" aria-label="Declarations in this module">
          <div className="sticky top-0 z-10 border-b border-line bg-surface p-2">
            <div className="relative">
              <Search
                aria-hidden
                size={13}
                className="pointer-events-none absolute inset-y-0 left-2 my-auto text-ink-muted"
              />
              <label htmlFor="decl-filter" className="sr-only">
                Filter declarations
              </label>
              <input
                id="decl-filter"
                type="search"
                className="input pl-7 text-[0.7rem]"
                value={filter}
                onChange={(event) => setFilter(event.target.value)}
                placeholder={`Filter ${data.decls.length} declarations…`}
              />
              {filter ? (
                <button
                  type="button"
                  className="absolute inset-y-0 right-1 my-auto grid size-5 place-items-center rounded text-ink-muted hover:text-ink"
                  onClick={() => setFilter("")}
                  aria-label="Clear declaration filter"
                >
                  <X aria-hidden size={11} />
                </button>
              ) : null}
            </div>
          </div>
          <div className="decl-list">
            {visibleDecls.map((decl) => (
              <button
                key={decl.name}
                type="button"
                className="decl-list-item"
                data-active={decl.name === selectedName ? "true" : undefined}
                onClick={() => setSelectedName(decl.name)}
                title={decl.name}
              >
                <i className="status-dot" data-status={decl.status} aria-hidden />
                <span className="decl-list-name">{decl.short_name}</span>
                <span className="decl-list-lines">
                  {decl.start_line}–{decl.end_line}
                </span>
              </button>
            ))}
            {visibleDecls.length === 0 ? (
              <p className="px-3 py-4 text-center text-[0.6875rem] text-ink-muted">
                No declarations match.
              </p>
            ) : null}
          </div>
        </aside>

        <div className="module-main">
          {selectedDecl ? (
            <section className="card mb-2.5 p-3" aria-label="Selected declaration">
              <div className="flex flex-wrap items-center gap-2">
                <StatusPill status={selectedDecl.status} />
                <span className="text-[0.6875rem] font-semibold tracking-wide text-ink-muted uppercase">
                  {kindLabel(selectedDecl.kind)}
                </span>
                <span className="font-mono text-[0.6875rem] text-ink">{selectedDecl.name}</span>
                <span className="ml-auto font-mono text-[0.6875rem] text-ink-muted">
                  lines {selectedDecl.start_line}–{selectedDecl.end_line}
                </span>
              </div>
              <pre className="decl-signature mt-2">{selectedDecl.signature}</pre>
              {selectedDecl.doc ? <p className="decl-doc">{selectedDecl.doc}</p> : null}
              {selectedDecl.book_refs.length > 0 ? (
                <div className="mt-2">
                  <p className="text-[0.6875rem] font-semibold tracking-wider text-ink-muted uppercase">
                    Referenced in the text
                  </p>
                  <BookRefs labels={selectedDecl.book_refs} />
                </div>
              ) : null}
            </section>
          ) : null}

          <div className="module-code-card">
            <div className="module-code-head">
              <span className="text-[0.6875rem] font-semibold tracking-wider text-ink-muted uppercase">
                Module source
              </span>
              <span className="text-[0.6875rem] text-ink-muted">
                {mergedTokens.length} typed tokens · {mergedStates.length} tactic steps
              </span>
              {selectedDecl ? (
                <button
                  type="button"
                  className="tool-button ml-auto"
                  onClick={() =>
                    scrollCodeLine(codeScrollRef.current, selectedDecl.start_line, "start")
                  }
                >
                  Jump to declaration
                </button>
              ) : null}
            </div>
            <div className="module-code-body">
              <div className="module-code-scroll" ref={codeScrollRef}>
                <LeanCode
                  source={data.source}
                  tokens={mergedTokens}
                  tacticStates={mergedStates}
                  selectedLine={selectedLine}
                  onSelectLine={(line) => {
                    loadTactics();
                    setSelectedLine(line);
                  }}
                  onOpenDecl={(name) => void openDecl(name)}
                  range={
                    selectedDecl
                      ? { start: selectedDecl.start_line, end: selectedDecl.end_line }
                      : null
                  }
                />
              </div>
              <Infoview state={tacticState} />
            </div>
          </div>

          <p className="mt-2 text-[0.6875rem] text-ink-muted">
            Click a line to pin its tactic state; use <kbd className="kbd">↑</kbd>{" "}
            <kbd className="kbd">↓</kbd> while the code pane is focused. Local declarations are
            buttons; Mathlib names open the documentation.
          </p>
        </div>
      </div>
    </div>
  );
}
