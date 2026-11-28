import { ArrowRight, Braces, FileCode2, Search, X } from "lucide-react";
import { useMemo, useState } from "react";
import { ProgressStack } from "../components/ProgressStack";
import { ErrorBlock, LoadingBlock } from "../components/States";
import { api } from "../lib/api";
import { useDocumentTitle, useQuery } from "../lib/hooks";
import { Link } from "../lib/router";
import type { LeanModuleSummary } from "../lib/types";
import { formatCount, percent } from "../lib/utils";

function moduleHref(module: string): string {
  return `/lean/${encodeURIComponent(module)}`;
}

function groupFor(module: string): string {
  const parts = module.split(".");
  if (parts.length > 2) return parts.slice(0, 2).join(".");
  if (parts.length === 2) return parts[0];
  return "Foundations";
}

function verified(module: LeanModuleSummary): number {
  return module.verified_count;
}

export function LeanPage() {
  useDocumentTitle("Lean modules");
  const query = useQuery("lean-modules", (signal) => api.leanModules(signal));
  const [search, setSearch] = useState("");
  const modules = useMemo(
    () => (query.data?.modules ?? []).slice().sort((a, b) => a.module.localeCompare(b.module)),
    [query.data],
  );

  const stats = useMemo(() => {
    let decls = 0;
    let checked = 0;
    let stated = 0;
    for (const module of modules) {
      decls += module.decl_count;
      checked += module.verified_count;
      stated += module.stated_count;
    }
    return { decls, checked, stated };
  }, [modules]);

  const filtered = useMemo(() => {
    const needle = search.trim().toLowerCase();
    if (!needle) return modules;
    return modules.filter(
      (module) =>
        module.module.toLowerCase().includes(needle) || module.file.toLowerCase().includes(needle),
    );
  }, [modules, search]);

  const grouped = useMemo(() => {
    const groups = new Map<string, LeanModuleSummary[]>();
    for (const module of filtered) {
      const key = groupFor(module.module);
      const bucket = groups.get(key);
      if (bucket) bucket.push(module);
      else groups.set(key, [module]);
    }
    return [...groups.entries()];
  }, [filtered]);

  if (query.loading && !query.data) {
    return (
      <div className="page-wrap">
        <LoadingBlock label="Loading Lean modules…" />
      </div>
    );
  }

  if (query.error || !query.data) {
    return (
      <div className="page-wrap">
        <ErrorBlock
          title="Lean index unavailable"
          message={query.error?.message ?? "No Lean modules were returned."}
          onRetry={query.retry}
        />
      </div>
    );
  }

  return (
    <div className="page-wrap page-enter">
      <header className="flex flex-wrap items-end justify-between gap-6">
        <div>
          <p className="eyebrow">
            <Braces aria-hidden size={13} />
            Formal workbench
          </p>
          <h1 className="display-title mt-3 text-[clamp(2rem,4.6vw,3.3rem)]">Lean modules</h1>
          <p className="lede mt-3 max-w-3xl text-[0.98rem]">
            Browse the Lean 4 development behind the text. Every module opens with its full source,
            hover types, and the tactic proof state at each step.
          </p>
        </div>
        <div className="flex gap-2">
          <Link to="/blueprint" className="btn">
            Coverage table
            <ArrowRight aria-hidden size={14} />
          </Link>
        </div>
      </header>

      <section className="mt-6 grid gap-3 sm:grid-cols-3" aria-label="Lean statistics">
        <div className="card p-4">
          <div className="stat-value">{formatCount(modules.length)}</div>
          <div className="stat-label mt-1">Modules</div>
        </div>
        <div className="card p-4">
          <div className="stat-value">{formatCount(stats.decls)}</div>
          <div className="stat-label mt-1">Declarations</div>
        </div>
        <div className="card p-4">
          <div className="stat-value text-ok">
            {stats.decls > 0 ? `${percent(stats.checked, stats.decls)}%` : "—"}
          </div>
          <div className="stat-label mt-1">Verified</div>
        </div>
      </section>

      <section className="card mt-3 p-4" aria-label="Overall Lean status">
        <div className="flex flex-wrap items-center justify-between gap-2 text-[0.6875rem] text-ink-muted">
          <span>{formatCount(stats.checked)} verified declarations</span>
          <span>{formatCount(stats.stated)} stated (sorry)</span>
        </div>
        <ProgressStack
          verified={stats.checked}
          stated={stats.stated}
          informal={Math.max(0, stats.decls - stats.checked - stats.stated)}
          className="mt-2 h-2"
        />
      </section>

      <div className="card mt-6 flex flex-wrap items-center gap-2 p-2.5">
        <div className="relative min-w-48 flex-1">
          <Search
            aria-hidden
            size={14}
            className="pointer-events-none absolute inset-y-0 left-2.5 my-auto text-ink-muted"
          />
          <label htmlFor="lean-search" className="sr-only">
            Filter modules
          </label>
          <input
            id="lean-search"
            className="input pl-8"
            type="search"
            value={search}
            onChange={(event) => setSearch(event.target.value)}
            placeholder="Filter by module or file path…"
            autoComplete="off"
          />
          {search ? (
            <button
              type="button"
              className="absolute inset-y-0 right-1.5 my-auto grid size-5 place-items-center rounded text-ink-muted hover:text-ink"
              onClick={() => setSearch("")}
              aria-label="Clear module filter"
            >
              <X aria-hidden size={12} />
            </button>
          ) : null}
        </div>
        <span className="text-[0.6875rem] text-ink-muted">
          {formatCount(filtered.length)} of {formatCount(modules.length)} modules
        </span>
      </div>

      {grouped.length === 0 ? (
        <div className="state-block">
          <h2>No modules match “{search}”</h2>
          Try a module name such as Optimization.ConvexGeometry.
        </div>
      ) : (
        <div className="mt-6 space-y-8">
          {grouped.map(([group, groupModules]) => (
            <section key={group} aria-label={group}>
              <div className="mb-2 flex items-baseline justify-between gap-3">
                <h2 className="font-mono text-[0.72rem] font-semibold tracking-wide text-ink-soft">
                  {group}
                </h2>
                <span className="text-[0.6875rem] text-ink-muted">
                  {groupModules.length} module{groupModules.length === 1 ? "" : "s"}
                </span>
              </div>
              <div className="table-shell">
                <table className="data-table">
                  <thead>
                    <tr>
                      <th scope="col">Module</th>
                      <th scope="col" className="hidden md:table-cell">
                        File
                      </th>
                      <th scope="col">Declarations</th>
                      <th scope="col">Coverage</th>
                      <th scope="col">
                        <span className="sr-only">Open</span>
                      </th>
                    </tr>
                  </thead>
                  <tbody>
                    {groupModules.map((module) => {
                      const total = module.decl_count;
                      const informal = Math.max(0, total - verified(module) - module.stated_count);
                      return (
                        <tr key={module.module}>
                          <td>
                            <Link
                              to={moduleHref(module.module)}
                              className="group flex items-center gap-2 no-underline"
                            >
                              <Braces aria-hidden size={13} className="flex-none text-accent" />
                              <span className="font-mono text-[0.72rem] text-ink group-hover:text-accent">
                                {module.module}
                              </span>
                            </Link>
                          </td>
                          <td className="hidden md:table-cell">
                            <span className="flex items-center gap-1 font-mono text-[0.6875rem] text-ink-muted">
                              <FileCode2 aria-hidden size={11} />
                              {module.file}
                            </span>
                          </td>
                          <td>
                            <span className="font-mono text-[0.6875rem]">{total}</span>
                          </td>
                          <td className="min-w-36">
                            <ProgressStack
                              verified={verified(module)}
                              stated={module.stated_count}
                              informal={informal}
                            />
                            <span className="mt-1 block text-[0.6875rem] text-ink-muted">
                              {verified(module)} verified · {module.stated_count} stated
                            </span>
                          </td>
                          <td>
                            <Link
                              to={moduleHref(module.module)}
                              className="tool-button"
                              aria-label={`Open ${module.module}`}
                            >
                              Open
                              <ArrowRight aria-hidden size={11} />
                            </Link>
                          </td>
                        </tr>
                      );
                    })}
                  </tbody>
                </table>
              </div>
            </section>
          ))}
        </div>
      )}
    </div>
  );
}
