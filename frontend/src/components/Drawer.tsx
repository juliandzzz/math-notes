import { X } from "lucide-react";
import { type ReactNode, useId } from "react";
import { useNativeModal } from "../lib/hooks";

export function Drawer({
  open,
  side = "right",
  title,
  hideHeader = false,
  onClose,
  children,
}: {
  open: boolean;
  side?: "left" | "right";
  title: string;
  hideHeader?: boolean;
  onClose: () => void;
  children: ReactNode;
}) {
  const { present, dialogProps } = useNativeModal(open, onClose);
  const titleId = useId();

  return (
    <dialog
      {...dialogProps}
      className="modal drawer"
      data-side={side}
      aria-labelledby={hideHeader ? undefined : titleId}
      aria-label={hideHeader ? title : undefined}
    >
      <div className="drawer-inner">
        {hideHeader ? null : (
          <div className="drawer-head">
            <h2 id={titleId}>{title}</h2>
            <button
              type="button"
              className="icon-button"
              onClick={onClose}
              aria-label={`Close ${title.toLowerCase()}`}
            >
              <X aria-hidden size={15} />
            </button>
          </div>
        )}
        <div className="drawer-body">{present ? children : null}</div>
      </div>
    </dialog>
  );
}
