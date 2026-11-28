import { ArrowLeftRight, Target } from "lucide-react";
import { useEffect, useMemo, useState } from "react";
import type { LeanGoal, LeanHypothesis, LeanTacticState } from "../../lib/types";

type ViewMode = "before" | "after" | "diff";

function hypothesisKey(hypothesis: LeanHypothesis): string {
  return `${hypothesis.names.join(" ")}:${hypothesis.type}`;
}

function HypothesisLine({
  hypothesis,
  diff,
}: {
  hypothesis: LeanHypothesis;
  diff?: "added" | "removed";
}) {
  return (
    <div className="hypothesis" data-diff={diff}>
      <span className="hypothesis-names">{hypothesis.names.join(" ")}</span>
      <span className="hypothesis-sep" aria-hidden>
        :
      </span>
      <span className="hypothesis-type">{hypothesis.type}</span>
      {hypothesis.value ? (
        <>
          <span className="hypothesis-sep" aria-hidden>
            :=
          </span>
          <span className="hypothesis-value">{hypothesis.value}</span>
        </>
      ) : null}
    </div>
  );
}

function GoalTarget({ target, diff }: { target: string; diff?: "removed" }) {
  return (
    <div className="goal-target" data-diff={diff}>
      <span className="sr-only">{diff === "removed" ? "Previous goal: " : "Goal: "}</span>
      <span className="goal-turnstile" aria-hidden>
        ⊢
      </span>
      <code className="goal-expr">{target}</code>
    </div>
  );
}

function GoalCard({
  goal,
  index,
  total,
  diff,
}: {
  goal: LeanGoal;
  index: number;
  total: number;
  diff?: "added" | "removed";
}) {
  const showTag = Boolean(goal.tag) || total > 1 || Boolean(diff);
  return (
    <div className="goal" data-diff={diff}>
      {showTag ? (
        <div className="goal-tag">
          {goal.tag ? (
            <span className="goal-case">case {goal.tag}</span>
          ) : (
            <span className="goal-tag-muted">goal {index + 1}</span>
          )}
        </div>
      ) : null}
      {goal.hypotheses.length > 0 ? (
        <div className="goal-hyps">
          {goal.hypotheses.map((hypothesis, hypothesisIndex) => (
            <HypothesisLine
              key={`${hypothesisKey(hypothesis)}-${hypothesisIndex}`}
              hypothesis={hypothesis}
              diff={diff}
            />
          ))}
        </div>
      ) : null}
      <GoalTarget target={goal.target} />
    </div>
  );
}

function GoalsList({ goals }: { goals: LeanGoal[] }) {
  if (goals.length === 0) {
    return <p className="goals-empty">∎ No goals remaining.</p>;
  }
  return (
    <>
      {goals.map((goal, index) => (
        <GoalCard
          key={`${goal.tag ?? "goal"}-${index}`}
          goal={goal}
          index={index}
          total={goals.length}
        />
      ))}
    </>
  );
}

function DiffGoals({ state }: { state: LeanTacticState }) {
  const rows = useMemo(() => {
    const length = Math.max(state.goals_before.length, state.goals_after.length);
    return Array.from({ length }, (_, index) => {
      const before = state.goals_before[index];
      const after = state.goals_after[index];
      const beforeKeys = new Map(
        (before?.hypotheses ?? []).map((hypothesis) => [hypothesisKey(hypothesis), hypothesis]),
      );
      const afterKeys = new Map(
        (after?.hypotheses ?? []).map((hypothesis) => [hypothesisKey(hypothesis), hypothesis]),
      );
      const removed = [...beforeKeys.entries()]
        .filter(([key]) => !afterKeys.has(key))
        .map(([, hypothesis]) => hypothesis);
      const added = [...afterKeys.entries()]
        .filter(([key]) => !beforeKeys.has(key))
        .map(([, hypothesis]) => hypothesis);
      const common = [...afterKeys.entries()]
        .filter(([key]) => beforeKeys.has(key))
        .map(([, hypothesis]) => hypothesis);
      return { before, after, removed, added, common, index };
    });
  }, [state]);

  if (state.goals_before.length === 0 && state.goals_after.length === 0) {
    return <p className="goals-empty">No tactic state recorded for this step.</p>;
  }

  return (
    <>
      {rows.map((row) => {
        const tag = row.after?.tag ?? row.before?.tag ?? null;
        const hasHyps = row.removed.length + row.common.length + row.added.length > 0;
        return (
          <div className="goal" key={row.index}>
            <div className="goal-tag">
              {tag ? (
                <span className="goal-case">case {tag}</span>
              ) : (
                <span className="goal-tag-muted">goal {row.index + 1}</span>
              )}
              {row.before && !row.after ? <span className="goal-closed"> · closed</span> : null}
            </div>
            {hasHyps ? (
              <div className="goal-hyps">
                {row.removed.map((hypothesis, index) => (
                  <HypothesisLine key={`removed-${index}`} hypothesis={hypothesis} diff="removed" />
                ))}
                {row.common.map((hypothesis, index) => (
                  <HypothesisLine key={`common-${index}`} hypothesis={hypothesis} />
                ))}
                {row.added.map((hypothesis, index) => (
                  <HypothesisLine key={`added-${index}`} hypothesis={hypothesis} diff="added" />
                ))}
              </div>
            ) : null}
            {row.before && row.before.target !== row.after?.target ? (
              <GoalTarget target={row.before.target} diff="removed" />
            ) : null}
            {row.after ? <GoalTarget target={row.after.target} /> : null}
          </div>
        );
      })}
    </>
  );
}

export function Infoview({ state }: { state: LeanTacticState | null }) {
  const [mode, setMode] = useState<ViewMode>("after");

  // A `by` boundary records no goals after it; show the goals it opens with.
  useEffect(() => {
    setMode(
      state && state.goals_after.length === 0 && state.goals_before.length > 0 ? "before" : "after",
    );
  }, [state]);

  const activeCount =
    state === null
      ? null
      : mode === "before"
        ? state.goals_before.length
        : mode === "after"
          ? state.goals_after.length
          : state.goals_after.length;
  const solved = state !== null && mode === "after" && activeCount === 0;

  return (
    <section className="infoview" aria-label="Tactic proof state">
      <div className="infoview-head">
        <span className="infoview-title">
          <Target aria-hidden size={12} className="flex-none" />
          <span className="truncate">Goals {state ? `· line ${state.line}` : ""}</span>
        </span>
        {activeCount !== null ? (
          <span className="infoview-count" data-solved={solved ? "true" : undefined}>
            {solved ? "∎ solved" : `${activeCount} ${activeCount === 1 ? "goal" : "goals"}`}
          </span>
        ) : null}
        <fieldset className="segmented">
          <legend className="sr-only">Proof state view</legend>
          {(
            [
              ["before", "Before"],
              ["after", "After"],
              ["diff", "Diff"],
            ] as const
          ).map(([value, label]) => (
            <button
              key={value}
              type="button"
              aria-pressed={mode === value}
              onClick={() => setMode(value)}
            >
              {label}
            </button>
          ))}
        </fieldset>
      </div>
      <div className="infoview-body">
        {state === null ? (
          <p className="goals-empty">
            <ArrowLeftRight aria-hidden size={12} className="mr-1 inline" />
            Select a tactic line to inspect its goals.
          </p>
        ) : mode === "before" ? (
          <GoalsList goals={state.goals_before} />
        ) : mode === "after" ? (
          <GoalsList goals={state.goals_after} />
        ) : (
          <DiffGoals state={state} />
        )}
      </div>
    </section>
  );
}
