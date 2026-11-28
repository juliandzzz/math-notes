import { autoUpdate, FloatingPortal, flip, offset, shift, useFloating } from "@floating-ui/react";
import { useEffect, useId } from "react";

export function TokenTooltip({
  element,
  text,
}: {
  element: HTMLElement | null;
  text: string | null;
}) {
  const id = useId();
  const open = Boolean(element && text);
  const {
    refs: { setFloating },
    floatingStyles,
    isPositioned,
  } = useFloating({
    open,
    elements: { reference: element },
    placement: "top-start",
    middleware: [offset(7), flip({ padding: 8 }), shift({ padding: 8 })],
    whileElementsMounted: autoUpdate,
  });

  useEffect(() => {
    if (!element || !text) return;
    element.setAttribute("aria-describedby", id);
    return () => element.removeAttribute("aria-describedby");
  }, [element, text, id]);

  if (!open) return null;
  return (
    <FloatingPortal>
      <div
        ref={setFloating}
        id={id}
        role="tooltip"
        className="token-tooltip"
        data-positioned={isPositioned}
        style={floatingStyles}
      >
        {text}
      </div>
    </FloatingPortal>
  );
}
