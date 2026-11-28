import { useCallback, useSyncExternalStore } from "react";

export type ThemeMode = "system" | "light" | "dark";
export type ResolvedTheme = "light" | "dark";

const STORAGE_KEY = "color-scheme";
const THEME_EVENT = "math-notes:theme";
const DARK_QUERY = "(prefers-color-scheme: dark)";

const listeners = new Set<() => void>();
let mode: ThemeMode = readStoredMode();
let initialized = false;

function readStoredMode(): ThemeMode {
  try {
    const stored = localStorage.getItem(STORAGE_KEY);
    return stored === "light" || stored === "dark" ? stored : "system";
  } catch {
    return "system";
  }
}

function systemTheme(): ResolvedTheme {
  return window.matchMedia(DARK_QUERY).matches ? "dark" : "light";
}

export function resolvedTheme(): ResolvedTheme {
  return mode === "system" ? systemTheme() : mode;
}

function notify(): void {
  for (const listener of listeners) listener();
}

function updateThemeColor(): void {
  const meta = document.querySelector('meta[name="theme-color"]');
  if (!meta) return;
  meta.setAttribute("content", resolvedTheme() === "dark" ? "#0f1218" : "#fdfcf9");
}

function apply(): void {
  const meta = document.querySelector('meta[name="color-scheme"]');
  meta?.setAttribute("content", mode === "system" ? "light dark" : mode);
  const root = document.documentElement;
  root.dataset.theme = mode;
  root.dataset.resolvedTheme = resolvedTheme();
  updateThemeColor();
  notify();
}

export function setTheme(next: ThemeMode): void {
  mode = next;
  try {
    if (next === "system") localStorage.removeItem(STORAGE_KEY);
    else localStorage.setItem(STORAGE_KEY, next);
  } catch {
    // Persistence is optional; keep the in-memory choice.
  }
  apply();
  window.dispatchEvent(new CustomEvent(THEME_EVENT, { detail: next }));
}

export function initTheme(): void {
  if (initialized) return;
  initialized = true;
  mode = readStoredMode();
  apply();

  const media = window.matchMedia(DARK_QUERY);
  media.addEventListener("change", () => {
    if (mode === "system") {
      document.documentElement.dataset.resolvedTheme = resolvedTheme();
      updateThemeColor();
      notify();
    }
  });

  window.addEventListener("storage", (event) => {
    if (event.key !== STORAGE_KEY && event.key !== null) return;
    mode = readStoredMode();
    apply();
  });
}

export function subscribeTheme(listener: () => void): () => void {
  listeners.add(listener);
  return () => listeners.delete(listener);
}

export function getThemeMode(): ThemeMode {
  return mode;
}

export function useTheme(): {
  mode: ThemeMode;
  resolved: ResolvedTheme;
  setMode: (next: ThemeMode) => void;
} {
  const current = useSyncExternalStore(subscribeTheme, getThemeMode, getThemeMode);
  const resolved = useSyncExternalStore(subscribeTheme, resolvedTheme, () => "light" as const);
  const setMode = useCallback((next: ThemeMode) => setTheme(next), []);
  return { mode: current, resolved, setMode };
}
