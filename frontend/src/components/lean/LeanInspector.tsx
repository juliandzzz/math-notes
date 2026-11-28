import {
  ArrowLeft,
  ArrowRight,
  Braces,
  Check,
  ChevronRight,
  Copy,
  ExternalLink,
  Maximize2,
  X,
} from "lucide-react";
import { useEffect, useMemo, useState } from "react";
import { api } from "../../lib/api";
import { useQuery } from "../../lib/hooks";
import { preferredTacticState, tacticStateIndexForLine } from "../../lib/mathml";
import { useNavigate } from "../../lib/router";
import type { LeanDecl, LeanTacticState, RefPreview } from "../../lib/types";
import { cn } from "../../lib/utils";
import { ErrorBlock, LoadingBlock } from "../States";
import { StatusPill } from "../StatusPill";
import { BookRefs } from "./BookRefs";
import { Infoview } from "./Infoview";
import { type InspectorTarget, useInspector } from "./InspectorContext";
import { LeanCode } from "./LeanCode";

interface LoadedTarget {
  decls: LeanDecl[];
  bookTargets: RefPreview[];
  source: string | null;
  startLine: number | null;
  endLine: number | null;
}

async function loadTarget(target: InspectorTarget, signal: AbortSignal): Promise<LoadedTarget> {
  if (target.kind === "label") {
    const response = await api.leanLabel(target.value, signal);
    return {
      decls: response.decls,
      bookTargets: [],
      source: null,
      startLine: null,
      endLine: null,
    };
  }
  if (target.kind === "decl") {
    const response = await api.leanDecl(target.value, signal);
    return {
      decls: [response.decl],
      bookTargets: response.book_targets,
      source: null,
      startLine: null,
      endLine: null,
    };
  }
  const response = await api.leanRegion(target.file, target.region, signal);
  return {
    decls: response.decls,
    bookTargets: [],
    source: response.source,
    startLine: response.start_line,
    endLine: response.end_line,
  };
}

function targetTitle(target: InspectorTarget): string {
  if (target.kind === "region") return `${target.file} · ${target.region}`;
  return target.value;
}

function targetKindLabel(target: InspectorTarget): string {
  if (target.kind === "label") return "Text label";
  if (target.kind === "decl") return "Declaration";
  return "Region";
}

export function LeanInspector() {
  const inspector = useInspector();
  const navigate = useNavigate();
  const target = inspector.target;
  const query = useQuery(
    target ? `lean:${target.kind}:${target.value}` : "lean:none",
    (signal) => (target ? loadTarget(target, signal) : Promise.resolve(null)),
    target !== null,
  );
  const [activeIndex, setActiveIndex] = useState(0);
  const [selectedLine, setSelectedLine] = useState<number | null>(null);
  const [copied, setCopied] = useState<"idle" | "ok" | "error">("idle");

  const payload = query.data as LoadedTarget | null;
  const decls = payload?.decls ?? [];
  const activeDecl = decls[activeIndex] ?? null;

  useEffect(() => {
    setActiveIndex(0);
    setSelectedLine(null);
    setCopied("idle");
  }, [target?.kind, target?.value]);

  const activeTokens = useMemo(() => {
    if (!payload) return [];
    if (payload.source) {
      const start = payload.startLine ?? 1;
      const end = payload.endLine ?? Number.POSITIVE_INFINITY;
      return payload.decls
        .flatMap((decl) => decl.tokens)
        .filter((token) => token.line >= start && token.line <= end);
    }
    return activeDecl?.tokens ?? [];
  }, [payload, activeDecl]);

  const activeTactics = useMemo(() => {
    if (!payload) return [];
    if (payload.source) {
      const start = payload.startLine ?? 1;
      const end = payload.endLine ?? Number.POSITIVE_INFINITY;
      return payload.decls
        .flatMap((decl) => decl.tactic_states)
        .filter((state) => state.line >= start && state.line <= end)
        .sort((a, b) => a.line - b.line);
    }
    return activeDecl?.tactic_states ?? [];
  }, [payload, activeDecl]);

  useEffect(() => {
    if (!activeDecl) return;
    if (payload?.source) {
      const start = payload.startLine ?? 1;
      const end = payload.endLine ?? Number.POSITIVE_INFINITY;
      const declStates = activeDecl.tactic_states.filter(
        (state) => state.line >= start && state.line <= end,
      );
      const preferred = preferredTacticState(declStates) ?? preferredTacticState(activeTactics);
      const fallback = Math.max(start, activeDecl.start_line);
      setSelectedLine(preferred?.line ?? fallback);
      return;
    }
    const preferred = preferredTacticState(activeTactics);
    setSelectedLine(preferred?.line ?? activeDecl.start_line);
  }, [activeDecl, activeTactics, payload?.source, payload?.startLine, payload?.endLine]);

  const source = payload?.source ?? activeDecl?.source ?? "";
  const lineOffset = payload?.source
    ? (payload.startLine ?? 1) - 1
    : Math.max(0, (activeDecl?.start_line ?? 1) - 1);

  const tacticState: LeanTacticState | null = useMemo(() => {
    if (selectedLine === null) return null;
    const index = tacticStateIndexForLine(activeTactics, selectedLine);
    return index >= 0 ? activeTactics[index] : null;
  }, [selectedLine, activeTactics]);

  const moduleName = activeDecl?.module ?? decls[0]?.module ?? null;

  const copy = async () => {
    if (!source) return;
    try {
      await navigator.clipboard.writeText(source);
      setCopied("ok");
      window.setTimeout(() => setCopied("idle"), 1600);
    } catch {
      setCopied("error");
    }
  };

  const openModule = () => {
    if (!moduleName) return;
    navigate(`/lean/${encodeURIComponent(moduleName)}`);
  };

  return (
    <aside className="inspector" aria-label="Lean inspector">
      <header className="inspector-head">
        <div className="inspector-title-row">
          <span className="inspector-eyebrow">
            <Braces aria-hidden size={13} />
            Lean inspector
          </span>
          <button
            type="button"
            className="icon-button ml-auto"
            onClick={inspector.close}
            title="Close Lean inspector"
            aria-label="Close Lean inspector"
          >
            <X aria-hidden size={15} />
          </button>
        </div>

        <div className="mt-1 flex items-center gap-0.5">
          <button
            type="button"
            className="icon-button"
            onClick={inspector.back}
            disabled={inspector.index <= 0}
            aria-label="Previous inspected declaration"
            title="Back"
          >
            <ArrowLeft aria-hidden size={14} />
          </button>
          <button
            type="button"
            className="icon-button"
            onClick={inspector.forward}
            disabled={inspector.index < 0 || inspector.index >= inspector.stack.length - 1}
            aria-label="Next inspected declaration"
            title="Forward"
          >
            <ArrowRight aria-hidden size={14} />
          </button>
          {target ? (
            <div className="min-w-0 flex-1">
              <div className="flex items-center gap-1.5">
                <span className="text-[0.6875rem] font-semibold tracking-wider text-ink-muted uppercase">
                  {targetKindLabel(target)}
                </span>
                <span className="inspector-target" title={targetTitle(target)}>
                  {targetTitle(target)}
                </span>
              </div>
            </div>
          ) : (
            <span className="text-[0.6875rem] text-ink-muted">Nothing selected</span>
          )}
        </div>

        {target ? (
          <>
            {decls.length > 1 ? (
              <div className="decl-tabs" role="tablist" aria-label="Linked declarations">
                {decls.map((decl, index) => (
                  <button
                    key={decl.name}
                    type="button"
                    role="tab"
                    aria-selected={index === activeIndex}
                    className="decl-tab"
                    title={decl.name}
                    onClick={() => setActiveIndex(index)}
                  >
                    {decl.short_name}
                  </button>
                ))}
              </div>
            ) : null}
            <div className="inspector-actions">
              {activeDecl ? <StatusPill status={activeDecl.status} /> : null}
              <button
                type="button"
                className="tool-button"
                onClick={() => void copy()}
                disabled={!source}
                aria-label={copied === "ok" ? "Copied Lean source" : "Copy Lean source"}
                title={copied === "ok" ? "Copied" : "Copy Lean source"}
              >
                {copied === "ok" ? <Check aria-hidden size={11} /> : <Copy aria-hidden size={11} />}
                {copied === "ok" ? "Copied" : copied === "error" ? "Copy failed" : "Copy"}
              </button>
              <button
                type="button"
                className="tool-button"
                onClick={openModule}
                disabled={!moduleName}
                aria-label="Open full Lean module"
                title="Open the full Lean module"
              >
                <Maximize2 aria-hidden size={11} />
                Full module
              </button>
              {source ? (
                <a
                  className="tool-button"
                  href={`https://live.lean-lang.org/#code=${encodeURIComponent(source)}`}
                  target="_blank"
                  rel="noreferrer noopener"
                  title="Open this code in the Lean 4 web playground"
                >
                  <ExternalLink aria-hidden size={11} />
                  Lean 4 Web
                </a>
              ) : null}
            </div>
          </>
        ) : null}
      </header>

      <div className="inspector-body">
        {!target ? (
          <div className="inspector-empty">
            <h2>Lean source</h2>
            <p>Choose “Lean source” beside a result or code listing to inspect it here.</p>
          </div>
        ) : query.loading ? (
          <LoadingBlock label="Loading Lean declaration…" />
        ) : query.error ? (
          <ErrorBlock
            title="Could not load this declaration"
            message={query.error.message}
            onRetry={query.retry}
          />
        ) : decls.length === 0 ? (
          <div className="inspector-empty">
            <Braces aria-hidden size={24} className="mx-auto text-ink-muted" />
            <h2>No formalization linked</h2>
            <p>This label has no Lean declaration in the current build.</p>
          </div>
        ) : activeDecl ? (
          <>
            <details className="decl-meta">
              <summary>
                <ChevronRight aria-hidden size={13} className="decl-meta-chevron" />
                {activeDecl.module}:{payload?.startLine ?? activeDecl.start_line}–
                {payload?.endLine ?? activeDecl.end_line}
              </summary>
              <div className="decl-meta-body">
                <pre className="decl-signature">{activeDecl.signature}</pre>
                {activeDecl.doc ? <div className="decl-doc">{activeDecl.doc}</div> : null}
                {activeDecl.book_refs.length > 0 ? (
                  <BookRefs labels={activeDecl.book_refs} />
                ) : null}
              </div>
            </details>
            <div className="inspector-scroll">
              <LeanCode
                source={source}
                tokens={activeTokens}
                lineOffset={lineOffset}
                tacticStates={activeTactics}
                selectedLine={selectedLine}
                onSelectLine={setSelectedLine}
                onOpenDecl={inspector.openDecl}
                range={
                  payload?.source && decls.length <= 1
                    ? null
                    : { start: activeDecl.start_line, end: activeDecl.end_line }
                }
                className={cn(payload?.source ? "region-code" : undefined)}
              />
            </div>
            <Infoview state={tacticState} />
          </>
        ) : null}
      </div>
    </aside>
  );
}
