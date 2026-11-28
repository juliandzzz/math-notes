import { Search, X } from "lucide-react";
import { Activity, useId, useRef, useState } from "react";
import type { ActiveHeadingStore } from "../lib/activeHeading";
import type { Heading, Manifest } from "../lib/types";
import { OutlineNav } from "./OutlineNav";
import { TocSidebar } from "./TocSidebar";

const tabs = [
  { id: "book", label: "The book" },
  { id: "chapter", label: "This chapter" },
] as const;

export type ReaderNavTab = (typeof tabs)[number]["id"];

export function ReaderNav({
  manifest,
  loading,
  error,
  currentPartId,
  slug,
  headings,
  headingStore,
  tab,
  onTabChange,
  onNavigate,
}: {
  manifest: Manifest | null;
  loading: boolean;
  error: Error | null;
  currentPartId: string | null;
  slug: string;
  headings: Heading[];
  headingStore: ActiveHeadingStore;
  tab: ReaderNavTab;
  onTabChange: (tab: ReaderNavTab) => void;
  onNavigate?: () => void;
}) {
  const id = useId();
  const [filter, setFilter] = useState("");
  const searchRef = useRef<HTMLInputElement>(null);
  const updateFilter = (value: string) => {
    setFilter(value);
    onTabChange("book");
  };
  return (
    <div className="reader-nav">
      <div className="toc-search">
        <Search
          aria-hidden
          size={13}
          className="pointer-events-none absolute inset-y-0 left-2 my-auto text-ink-muted"
        />
        <label htmlFor={`${id}-filter`} className="sr-only">
          Filter the table of contents
        </label>
        <input
          ref={searchRef}
          id={`${id}-filter`}
          type="search"
          value={filter}
          onChange={(event) => updateFilter(event.target.value)}
          placeholder="Filter contents…"
          autoComplete="off"
        />
        {filter ? (
          <button
            type="button"
            className="absolute inset-y-0 right-1 my-auto grid h-5 w-5 place-items-center rounded text-ink-muted hover:text-ink"
            onClick={() => {
              updateFilter("");
              searchRef.current?.focus();
            }}
            aria-label="Clear contents filter"
          >
            <X aria-hidden size={12} />
          </button>
        ) : null}
      </div>
      <div className="reader-nav-tabs" role="tablist" aria-label="Contents">
        {tabs.map(({ id: value, label }) => (
          <button
            key={value}
            id={`${id}-${value}`}
            type="button"
            role="tab"
            aria-selected={tab === value}
            tabIndex={tab === value ? 0 : -1}
            onClick={() => onTabChange(value)}
            onKeyDown={(event) => {
              let next: ReaderNavTab;
              switch (event.key) {
                case "Home":
                  next = "book";
                  break;
                case "End":
                  next = "chapter";
                  break;
                case "ArrowLeft":
                case "ArrowRight":
                  next = value === "book" ? "chapter" : "book";
                  break;
                default:
                  return;
              }
              event.preventDefault();
              onTabChange(next);
              document.getElementById(`${id}-${next}`)?.focus();
            }}
          >
            {label}
          </button>
        ))}
      </div>
      <div
        className="reader-nav-panel"
        role="tabpanel"
        aria-labelledby={`${id}-book`}
        tabIndex={tab === "book" ? 0 : undefined}
        hidden={tab !== "book"}
      >
        <TocSidebar
          manifest={manifest}
          loading={loading}
          error={error}
          currentSlug={slug}
          currentPartId={currentPartId}
          filter={filter}
          visible={tab === "book"}
          onNavigate={onNavigate}
        />
      </div>
      <div
        className="reader-nav-panel"
        role="tabpanel"
        aria-labelledby={`${id}-chapter`}
        tabIndex={tab === "chapter" ? 0 : undefined}
        hidden={tab !== "chapter"}
      >
        <Activity mode={tab === "chapter" ? "visible" : "hidden"}>
          <div className="outline-scroll" key={slug}>
            <OutlineNav
              slug={slug}
              headings={headings}
              headingStore={headingStore}
              onNavigate={onNavigate}
            />
          </div>
        </Activity>
      </div>
    </div>
  );
}
