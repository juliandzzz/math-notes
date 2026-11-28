import { cn } from "../lib/utils";

export function ProgressStack({
  verified,
  stated,
  informal,
  label,
  className,
}: {
  verified: number;
  stated: number;
  informal: number;
  label?: string;
  className?: string;
}) {
  const total = Math.max(0, verified) + Math.max(0, stated) + Math.max(0, informal);
  const share = (value: number) => (total > 0 ? `${(value / total) * 100}%` : "0%");
  return (
    <div
      className={cn("progress-stack", className)}
      role="img"
      aria-label={
        label ?? `${verified} verified, ${stated} stated, ${informal} informal of ${total}`
      }
      title={`${verified} verified · ${stated} stated · ${informal} informal`}
    >
      {verified > 0 ? (
        <span data-segment="verified" style={{ inlineSize: share(verified) }} />
      ) : null}
      {stated > 0 ? <span data-segment="stated" style={{ inlineSize: share(stated) }} /> : null}
      {informal > 0 ? (
        <span data-segment="informal" style={{ inlineSize: share(informal) }} />
      ) : null}
    </div>
  );
}
