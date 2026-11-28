import type { BlueprintStatus, LeanStatus } from "../lib/types";
import { cn } from "../lib/utils";

const LABELS: Record<LeanStatus | BlueprintStatus | "none", string> = {
  verified: "Verified",
  stated: "Stated",
  informal: "Informal",
  none: "No Lean",
};

export function StatusPill({
  status,
  className,
  label,
}: {
  status: LeanStatus | BlueprintStatus | "none";
  className?: string;
  label?: string;
}) {
  return (
    <span className={cn("status-pill", className)} data-status={status}>
      {label ?? LABELS[status]}
    </span>
  );
}
