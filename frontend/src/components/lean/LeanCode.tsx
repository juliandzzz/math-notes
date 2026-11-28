import {
  type KeyboardEvent,
  type MouseEvent,
  useEffect,
  useId,
  useMemo,
  useRef,
  useState,
} from "react";
import { buildTokenLines } from "../../lib/mathml";
import type { LeanTacticState, LeanToken } from "../../lib/types";
import { cn } from "../../lib/utils";
import { TokenTooltip } from "./TokenTooltip";

interface LeanCodeProps {
  source: string;
  tokens: LeanToken[];
  lineOffset?: number;
  tacticStates?: LeanTacticState[];
  selectedLine: number | null;
  onSelectLine: (line: number) => void;
  onOpenDecl: (name: string) => void;
  range?: { start: number; end: number } | null;
  className?: string;
}

function tooltipText(token: LeanToken): string | undefined {
  const parts: string[] = [];
  if (token.type_info) parts.push(token.type_info);
  if (token.doc) parts.push(token.doc);
  return parts.length > 0 ? parts.join("\n\n") : undefined;
}

function scrollLineIntoScrollParent(lineEl: HTMLElement): void {
  let parent = lineEl.parentElement;
  while (parent && parent !== document.body && parent !== document.documentElement) {
    const style = window.getComputedStyle(parent);
    const overflowY = style.overflowY;
    if (
      (overflowY === "auto" || overflowY === "scroll") &&
      parent.scrollHeight > parent.clientHeight
    ) {
      const pRect = parent.getBoundingClientRect();
      const lRect = lineEl.getBoundingClientRect();
      const relTop = lRect.top - pRect.top + parent.scrollTop;
      const relBottom = relTop + lRect.height;
      if (relTop < parent.scrollTop + 20) {
        parent.scrollTop = Math.max(0, relTop - 20);
      } else if (relBottom > parent.scrollTop + parent.clientHeight - 20) {
        parent.scrollTop = Math.max(0, relBottom - parent.clientHeight + 20);
      }
      return;
    }
    parent = parent.parentElement;
  }
}

export function LeanCode({
  source,
  tokens,
  lineOffset = 0,
  tacticStates = [],
  selectedLine,
  onSelectLine,
  onOpenDecl,
  range,
  className,
}: LeanCodeProps) {
  const containerRef = useRef<HTMLElement>(null);
  const helpId = useId();
  const [tip, setTip] = useState<{ element: HTMLElement; text: string } | null>(null);
  const lines = useMemo(
    () => buildTokenLines(source, tokens, lineOffset),
    [source, tokens, lineOffset],
  );
  const tacticLines = useMemo(
    () => new Set(tacticStates.map((state) => state.line)),
    [tacticStates],
  );

  useEffect(() => {
    setTip(null);
  }, [source]);

  useEffect(() => {
    if (!selectedLine) return;
    const line = containerRef.current?.querySelector<HTMLElement>(`[data-line="${selectedLine}"]`);
    if (line) scrollLineIntoScrollParent(line);
  }, [selectedLine]);

  useEffect(() => {
    if (!tip) return;
    const onKey = (event: globalThis.KeyboardEvent) => {
      if (event.key === "Escape") setTip(null);
    };
    window.addEventListener("keydown", onKey);
    return () => window.removeEventListener("keydown", onKey);
  }, [tip]);

  const showTipFor = (target: EventTarget | null) => {
    if (!(target instanceof Element)) return;
    const element = target.closest<HTMLElement>("[data-tip]");
    const text = element?.getAttribute("data-tip");
    if (element && text) setTip({ element, text });
  };

  const hideTipFor = (target: EventTarget | null) => {
    if (!(target instanceof Element)) return;
    const element = target.closest<HTMLElement>("[data-tip]");
    setTip((previous) => (previous && previous.element === element ? null : previous));
  };

  const stepTactic = (direction: 1 | -1) => {
    const steps = [...new Set(tacticStates.map((state) => state.line))].sort((a, b) => a - b);
    if (steps.length === 0) return;
    const current = selectedLine ?? -1;
    if (direction > 0) {
      const next = steps.find((line) => line > current) ?? steps[steps.length - 1];
      onSelectLine(next);
    } else {
      const previous = [...steps].reverse().find((line) => line < current) ?? steps[0];
      onSelectLine(previous);
    }
  };

  const onKeyDown = (event: KeyboardEvent<HTMLElement>) => {
    if (event.altKey || event.metaKey || event.ctrlKey) return;
    if (event.key !== "ArrowDown" && event.key !== "ArrowUp") return;
    if (tacticStates.length === 0) return;
    event.preventDefault();
    stepTactic(event.key === "ArrowDown" ? 1 : -1);
  };

  const onClick = (event: MouseEvent<HTMLElement>) => {
    if (!(event.target instanceof Element)) return;
    const lineElement = event.target.closest<HTMLElement>(".code-line");
    if (!lineElement) return;
    const line = Number(lineElement.dataset.line);
    if (Number.isFinite(line)) onSelectLine(line);
  };

  return (
    <section
      ref={containerRef}
      aria-label="Lean source"
      aria-describedby={tacticStates.length > 0 ? helpId : undefined}
      className={cn("lean-code", className)}
      tabIndex={0}
      onKeyDown={onKeyDown}
      onClick={onClick}
      onPointerOver={(event) => showTipFor(event.target)}
      onPointerOut={(event) => hideTipFor(event.target)}
      onFocus={(event) => showTipFor(event.target)}
      onBlur={(event) => hideTipFor(event.target)}
    >
      {tacticStates.length > 0 ? (
        <p id={helpId} className="sr-only">
          Click a line to inspect its tactic state; use the up and down arrow keys to step between
          tactics.
        </p>
      ) : null}
      {lines.map((segments, index) => {
        const line = lineOffset + index + 1;
        const inRange = range ? line >= range.start && line <= range.end : false;
        return (
          <div
            key={line}
            className="code-line"
            data-line={line}
            data-selected={selectedLine === line ? "true" : undefined}
            data-in-decl={inRange && selectedLine !== line ? "true" : undefined}
            data-tactic={tacticLines.has(line) ? "true" : undefined}
          >
            <span className="lineno" aria-hidden>
              {line}
            </span>
            <code>
              {segments.map((segment, segmentIndex) => {
                const token = segment.token;
                if (!token) {
                  if (segment.lexicalKind) {
                    return (
                      <span key={segmentIndex} className={`tok-${segment.lexicalKind}`}>
                        {segment.text}
                      </span>
                    );
                  }
                  return <span key={segmentIndex}>{segment.text === "" ? " " : segment.text}</span>;
                }
                const tokenClass = `lean-token tok-${token.kind}`;
                const tipText = tooltipText(token);
                if (token.target_decl && token.is_local_module) {
                  return (
                    <button
                      key={segmentIndex}
                      type="button"
                      className={cn(tokenClass, "lean-token-local")}
                      data-tip={tipText}
                      title={`Inspect ${token.target_decl}`}
                      onClick={(event) => {
                        event.stopPropagation();
                        setTip(null);
                        onOpenDecl(token.target_decl as string);
                      }}
                    >
                      {segment.text}
                    </button>
                  );
                }
                if (token.target_url) {
                  return (
                    <a
                      key={segmentIndex}
                      href={token.target_url}
                      target="_blank"
                      rel="noreferrer noopener"
                      className={cn(tokenClass, "lean-token-external")}
                      data-tip={tipText}
                      title={`${token.target_decl ?? "Declaration"} · Mathlib docs`}
                      onClick={(event) => event.stopPropagation()}
                    >
                      {segment.text}
                    </a>
                  );
                }
                return (
                  <span key={segmentIndex} className={tokenClass} data-tip={tipText}>
                    {segment.text}
                  </span>
                );
              })}
            </code>
          </div>
        );
      })}
      <TokenTooltip element={tip?.element ?? null} text={tip?.text ?? null} />
    </section>
  );
}
