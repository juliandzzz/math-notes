import type { PageLink } from "./types";

const PREFIX = "math-notes:";

function read<T>(key: string, fallback: T): T {
  try {
    const raw = localStorage.getItem(PREFIX + key);
    if (raw === null) return fallback;
    return JSON.parse(raw) as T;
  } catch {
    return fallback;
  }
}

function write(key: string, value: unknown): void {
  try {
    localStorage.setItem(PREFIX + key, JSON.stringify(value));
  } catch {
    // Storage can be unavailable (private mode, blocked storage access). The UI
    // keeps working from memory; only persistence is lost.
  }
}

export interface LastPage extends PageLink {
  part_title?: string;
}

export const storage = {
  lastPage(): LastPage | null {
    return read<LastPage | null>("last-page", null);
  },
  setLastPage(page: LastPage): void {
    write("last-page", page);
  },
  tocExpanded(): Record<string, boolean> {
    return read<Record<string, boolean>>("toc-expanded", {});
  },
  setTocExpanded(value: Record<string, boolean>): void {
    write("toc-expanded", value);
  },
  readerFontSize(): number {
    const value = read<number>("reader-font-size", 19);
    return Number.isFinite(value) ? Math.min(24, Math.max(15, value)) : 19;
  },
  setReaderFontSize(value: number): void {
    write("reader-font-size", value);
  },
  tocOpen(): boolean {
    return read<boolean>("toc-open", true);
  },
  setTocOpen(value: boolean): void {
    write("toc-open", value);
  },
  scrollPosition(slug: string): number {
    return read<number>(`scroll:${slug}`, 0);
  },
  setScrollPosition(slug: string, value: number): void {
    write(`scroll:${slug}`, value);
  },
};

export function recordLastPage(page: LastPage): void {
  storage.setLastPage(page);
}
