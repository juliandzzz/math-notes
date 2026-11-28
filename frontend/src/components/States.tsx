import { Info, LoaderCircle, RefreshCw, SearchX } from "lucide-react";
import type { ReactNode } from "react";

export function LoadingBlock({ label = "Loading…" }: { label?: string }) {
  return (
    <div className="state-block" role="status" aria-live="polite">
      <LoaderCircle className="spinner text-accent" aria-hidden size={22} />
      <p>{label}</p>
    </div>
  );
}

export function ErrorBlock({
  title = "Something went wrong",
  message,
  onRetry,
  children,
}: {
  title?: string;
  message: string;
  onRetry?: () => void;
  children?: ReactNode;
}) {
  return (
    <div className="state-block" role="alert">
      <Info className="text-warn" aria-hidden size={22} />
      <h2>{title}</h2>
      <p>{message}</p>
      {onRetry ? (
        <button type="button" className="btn" onClick={onRetry}>
          <RefreshCw aria-hidden size={14} />
          Try again
        </button>
      ) : null}
      {children}
    </div>
  );
}

export function EmptyBlock({
  title,
  message,
  action,
}: {
  title: string;
  message: string;
  action?: ReactNode;
}) {
  return (
    <div className="state-block">
      <SearchX className="text-ink-muted" aria-hidden size={22} />
      <h2>{title}</h2>
      <p>{message}</p>
      {action}
    </div>
  );
}
