import {
  autoUpdate,
  FloatingFocusManager,
  FloatingPortal,
  flip,
  offset,
  safePolygon,
  shift,
  size,
  useDismiss,
  useFloating,
  useHover,
  useInteractions,
} from "@floating-ui/react";
import { LoaderCircle, X } from "lucide-react";
import {
  type FocusEvent,
  type PointerEvent,
  useCallback,
  useEffect,
  useId,
  useLayoutEffect,
  useMemo,
  useRef,
  useState,
} from "react";
import { createPortal } from "react-dom";
import { loadRef, prefetchRef } from "../lib/api";
import { hrefToAppPath, Link } from "../lib/router";
import { sanitizePreview } from "../lib/sanitize";
import type { RefPreview } from "../lib/types";
import { kindLabel } from "../lib/utils";
import { FormattedTitle } from "./FormattedTitle";

interface Reference {
  label: string;
  element: HTMLAnchorElement;
}

interface PreviewTarget extends Reference {
  activation: "hover" | "focus" | "press";
}

type Dismissal = "explicit" | "outside" | "interest-lost";

export function referenceLabel(anchor: HTMLAnchorElement): string | undefined {
  if (
    anchor.hasAttribute("download") ||
    (anchor.target && anchor.target.toLowerCase() !== "_self")
  ) {
    return undefined;
  }
  return anchor.dataset.ref;
}

function referenceFrom(node: EventTarget | null): Reference | undefined {
  const element =
    node instanceof Element ? node.closest<HTMLAnchorElement>("a[href][data-ref]") : null;
  const label = element && referenceLabel(element);
  if (element && label) return { label, element };
}

export function useReferencePreview(onOpenLean: (label: string) => void) {
  const id = useId();
  const [target, setTarget] = useState<PreviewTarget | null>(null);
  const hoverTimer = useRef<number | undefined>(undefined);
  const restoringFocus = useRef(false);

  const cancelHover = useCallback(() => {
    window.clearTimeout(hoverTimer.current);
    hoverTimer.current = undefined;
  }, []);
  useEffect(() => cancelHover, [cancelHover]);

  const close = useCallback(() => {
    cancelHover();
    setTarget(null);
  }, [cancelHover]);

  const onPointerOver = (event: PointerEvent<HTMLElement>) => {
    if (event.pointerType !== "mouse") return;
    const reference = referenceFrom(event.target);
    if (!reference) return;
    const related = event.relatedTarget;
    if (related instanceof Node && reference.element.contains(related)) return;

    cancelHover();
    if (target?.activation === "press" || target?.element === reference.element) return;
    prefetchRef(reference.label);
    hoverTimer.current = window.setTimeout(() => {
      hoverTimer.current = undefined;
      const focus = document.activeElement;
      if (document.getElementById(id)?.contains(focus)) return;
      setTarget((current) =>
        current?.activation === "press" || current?.element.contains(focus)
          ? current
          : { ...reference, activation: "hover" },
      );
    }, 280);
  };

  const onPointerOut = (event: PointerEvent<HTMLElement>) => {
    if (event.pointerType !== "mouse") return;
    const reference = referenceFrom(event.target);
    const related = event.relatedTarget;
    if (reference && !(related instanceof Node && reference.element.contains(related))) {
      cancelHover();
    }
  };

  const onFocus = (event: FocusEvent<HTMLElement>) => {
    if (restoringFocus.current) return;
    const reference = referenceFrom(event.target);
    if (!reference?.element.matches(":focus-visible")) return;
    cancelHover();
    setTarget((current) =>
      current?.element === reference.element && current.activation === "press"
        ? current
        : { ...reference, activation: "focus" },
    );
  };

  const activate = (element: HTMLAnchorElement): boolean => {
    const label = referenceLabel(element);
    if (!label) return false;
    cancelHover();
    setTarget({ label, element, activation: "press" });
    return true;
  };

  const card = target && (
    <Hovercard
      key={target.label}
      id={id}
      target={target}
      onOpenLean={onOpenLean}
      onDismiss={(reason) => {
        if (reason !== "interest-lost") cancelHover();
        if (
          reason === "explicit" &&
          document.getElementById(id)?.contains(document.activeElement)
        ) {
          restoringFocus.current = true;
          target.element.focus({ preventScroll: true });
          restoringFocus.current = false;
        }
        setTarget((current) => (current?.element === target.element ? null : current));
      }}
    />
  );

  return { referenceEvents: { onPointerOver, onPointerOut, onFocus }, activate, close, card };
}

function Hovercard({
  id,
  target,
  onDismiss,
  onOpenLean,
}: {
  id: string;
  target: PreviewTarget;
  onDismiss: (reason: Dismissal) => void;
  onOpenLean: (label: string) => void;
}) {
  const { element, label, activation } = target;
  const titleId = useId();
  const [preview, setPreview] = useState<RefPreview | "unavailable" | null>(null);
  const [tabOrderHost] = useState(() => {
    const host = document.createElement("span");
    host.style.display = "contents";
    return host;
  });

  useLayoutEffect(() => {
    // The anchor is generated HTML. Put the portal’s focus guards immediately
    // after it without putting the card itself inside the clipped reader.
    element.after(tabOrderHost);
    element.setAttribute("aria-controls", id);
    element.setAttribute("aria-expanded", "true");
    return () => {
      element.removeAttribute("aria-controls");
      element.setAttribute("aria-expanded", "false");
      tabOrderHost.remove();
    };
  }, [element, id, tabOrderHost]);

  useEffect(() => {
    let cancelled = false;
    loadRef(label).then(
      (data) => {
        if (!cancelled) setPreview(data);
      },
      () => {
        if (!cancelled) setPreview("unavailable");
      },
    );
    return () => {
      cancelled = true;
    };
  }, [label]);

  const data = preview === "unavailable" ? null : preview;
  const html = useMemo(() => (data ? sanitizePreview(data.preview_html) : ""), [data]);
  const { refs, floatingStyles, context, isPositioned, placement } = useFloating({
    open: true,
    elements: { reference: element },
    onOpenChange(next, _event, reason) {
      if (next) return;
      if (reason === "hover" || reason === "safe-polygon") {
        const focus = document.activeElement;
        if (element.contains(focus) || refs.floating.current?.contains(focus)) return;
      }
      if (reason === "escape-key") onDismiss("explicit");
      else if (reason === "outside-press") onDismiss("outside");
      else onDismiss("interest-lost");
    },
    placement: "bottom-start",
    strategy: "fixed",
    middleware: [
      offset(9),
      flip({ padding: 12, fallbackAxisSideDirection: "end" }),
      shift({ padding: 12 }),
      size({
        padding: 12,
        apply({ availableWidth, availableHeight, elements }) {
          elements.floating.style.maxInlineSize = `${Math.max(0, Math.min(560, availableWidth))}px`;
          elements.floating.style.maxBlockSize = `${Math.max(0, Math.min(480, availableHeight))}px`;
        },
      }),
    ],
    whileElementsMounted: autoUpdate,
  });
  const handleClose = useMemo(() => safePolygon({ requireIntent: false }), []);
  const hover = useHover(context, {
    enabled: activation === "hover",
    mouseOnly: true,
    move: false,
    delay: { close: 140 },
    handleClose,
  });
  const dismiss = useDismiss(context);
  const { getFloatingProps } = useInteractions([hover, dismiss]);

  return createPortal(
    <FloatingPortal>
      <FloatingFocusManager context={context} modal={false} initialFocus={-1} returnFocus={false}>
        <div
          {...getFloatingProps({
            id,
            ref: refs.setFloating,
            style: floatingStyles,
            className: "hovercard",
            role: "dialog",
            "aria-labelledby": titleId,
          })}
          data-positioned={isPositioned}
          data-placement={placement}
        >
          <div className="hovercard-header">
            <span className="hovercard-kind">{data ? kindLabel(data.kind) : "Preview"}</span>
            {data?.number ? <span className="hovercard-number">{data.number}</span> : null}
            <h2 id={titleId} className="hovercard-title">
              <FormattedTitle text={data?.title ?? label} />
            </h2>
            <button
              type="button"
              className="hovercard-close"
              aria-label="Close preview"
              onClick={() => onDismiss("explicit")}
            >
              <X size={14} aria-hidden />
            </button>
          </div>

          {data ? (
            <div className="hovercard-preview" dangerouslySetInnerHTML={{ __html: html }} />
          ) : (
            <div className="hovercard-loading">
              {preview === null ? (
                <>
                  <LoaderCircle className="spinner mx-auto mb-2" aria-hidden size={18} />
                  Loading preview…
                </>
              ) : (
                "Preview unavailable."
              )}
            </div>
          )}

          <div className="hovercard-actions">
            <Link to={hrefToAppPath(element)} className="hovercard-action">
              Open reference
            </Link>
            {data && data.lean_refs.length > 0 ? (
              <button
                type="button"
                className="hovercard-action"
                onClick={() => {
                  onDismiss("explicit");
                  onOpenLean(label);
                }}
              >
                Lean source
              </button>
            ) : null}
          </div>
        </div>
      </FloatingFocusManager>
    </FloatingPortal>,
    tabOrderHost,
  );
}
