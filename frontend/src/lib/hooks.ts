import {
  type PointerEvent as ReactPointerEvent,
  type SyntheticEvent,
  useCallback,
  useEffect,
  useEffectEvent,
  useLayoutEffect,
  useRef,
  useState,
  useSyncExternalStore,
} from "react";

export interface QueryState<T> {
  data: T | null;
  error: Error | null;
  loading: boolean;
  isStale: boolean;
  retry: () => void;
}

const QUERY_CACHE_LIMIT = 80;
interface CacheEntry<T> {
  value: T;
}

const queryCache = new Map<string, CacheEntry<unknown>>();
const queryInflight = new Map<string, Promise<unknown>>();
const cacheListeners = new Set<() => void>();

function subscribeToCache(listener: () => void) {
  cacheListeners.add(listener);
  return () => {
    cacheListeners.delete(listener);
  };
}

function notifyCacheListeners() {
  for (const listener of cacheListeners) listener();
}

function writeCache<T>(key: string, value: T): void {
  queryCache.delete(key);
  queryCache.set(key, { value });
  if (queryCache.size > QUERY_CACHE_LIMIT) {
    const oldest = queryCache.keys().next();
    if (!oldest.done) queryCache.delete(oldest.value);
  }
  notifyCacheListeners();
}

export function prefetchQuery<T>(key: string, fetcher: (signal: AbortSignal) => Promise<T>): void {
  if (queryCache.has(key) || queryInflight.has(key)) return;
  const controller = new AbortController();
  const promise = fetcher(controller.signal)
    .then((data) => {
      if (queryInflight.get(key) === promise) writeCache(key, data);
      return data;
    })
    .finally(() => {
      if (queryInflight.get(key) === promise) queryInflight.delete(key);
    });
  queryInflight.set(key, promise);
  void promise.catch(() => undefined);
}

interface QueryResult<T> {
  key: string;
  attempt: number | null;
  data: T | null;
  error: Error | null;
}

export function useQuery<T>(
  key: string,
  fetcher: (signal: AbortSignal) => Promise<T>,
  enabled = true,
): QueryState<T> {
  const fetchCurrent = useEffectEvent(fetcher);
  const [attempt, setAttempt] = useState(0);
  const readSnapshot = () =>
    enabled ? (queryCache.get(key) as CacheEntry<T> | undefined) : undefined;
  const cached = useSyncExternalStore(subscribeToCache, readSnapshot, readSnapshot);
  const [result, setResult] = useState<QueryResult<T> | null>(null);
  const activeRequest = useRef<{ key: string; controller: AbortController } | null>(null);

  useEffect(() => {
    if (!enabled) {
      setResult(null);
      return;
    }
    if (queryCache.has(key)) return;
    setResult((previous) => (previous?.data == null ? null : { ...previous, attempt: null }));
    const controller = new AbortController();
    activeRequest.current = { key, controller };
    const existing = queryInflight.get(key) as Promise<T> | undefined;
    const promise = existing ?? fetchCurrent(controller.signal);
    promise.then(
      (data) => {
        if (controller.signal.aborted) return;
        if (!existing) writeCache(key, data);
        setResult({ key, attempt, data, error: null });
      },
      (error: unknown) => {
        if (controller.signal.aborted) return;
        setResult({
          key,
          attempt,
          data: null,
          error: error instanceof Error ? error : new Error(String(error)),
        });
      },
    );
    // The prefetch, if shared, owns a different signal and continues warming the cache.
    return () => {
      activeRequest.current = null;
      controller.abort();
    };
  }, [key, enabled, attempt]);

  useEffect(() => {
    if (!cached) return;
    // Promote only committed reads; snapshots must not change LRU order.
    if (queryCache.get(key) === cached) {
      queryCache.delete(key);
      queryCache.set(key, cached);
    }
    setResult((previous) =>
      previous?.key === key &&
      previous.attempt === attempt &&
      previous.error === null &&
      Object.is(previous.data, cached.value)
        ? previous
        : { key, attempt, data: cached.value, error: null },
    );
  }, [key, attempt, cached]);

  const retry = () => {
    if (activeRequest.current?.key === key) activeRequest.current.controller.abort();
    queryInflight.delete(key);
    if (queryCache.delete(key)) notifyCacheListeners();
    setAttempt((value) => value + 1);
  };

  if (!enabled) return { data: null, error: null, loading: false, isStale: false, retry };
  if (cached) return { data: cached.value, error: null, loading: false, isStale: false, retry };
  const settled = result?.key === key && result.attempt === attempt;
  return {
    data: result?.data ?? null,
    error: settled ? result.error : null,
    loading: !settled,
    isStale: result?.data != null && result.key !== key,
    retry,
  };
}

/** Returns true only after `active` has remained true for `delayMs` milliseconds. */
export function useDelayedTrue(active: boolean, delayMs: number): boolean {
  const [shown, setShown] = useState(false);
  useEffect(() => {
    if (!active) {
      setShown(false);
      return;
    }
    const timer = window.setTimeout(() => setShown(true), delayMs);
    return () => window.clearTimeout(timer);
  }, [active, delayMs]);
  return active && shown;
}

export function useMediaQuery(query: string): boolean {
  const subscribe = useCallback(
    (listener: () => void) => {
      const media = window.matchMedia(query);
      media.addEventListener("change", listener);
      return () => media.removeEventListener("change", listener);
    },
    [query],
  );
  return useSyncExternalStore(
    subscribe,
    () => window.matchMedia(query).matches,
    () => false,
  );
}

export function useDebouncedValue<T>(value: T, delay: number): T {
  const [debounced, setDebounced] = useState(value);
  useEffect(() => {
    const timer = window.setTimeout(() => setDebounced(value), delay);
    return () => window.clearTimeout(timer);
  }, [value, delay]);
  return debounced;
}

/**
 * True from the first render where `value` is true onwards. A lazily loaded overlay mounts
 * on first use and then stays mounted, so it keeps its state and can close itself.
 */
export function useLatch(value: boolean): boolean {
  const [latched, setLatched] = useState(value);
  if (value && !latched) setLatched(true);
  return latched || value;
}

export function useDocumentTitle(title: string | null | undefined): void {
  useEffect(() => {
    document.title = title ? `${title} · Mathematics Notes` : "Mathematics Notes";
  }, [title]);
}

export function useLocalStorageValue<T>(
  read: () => T,
  write: (value: T) => void,
): [T, (value: T) => void] {
  const [value, setValue] = useState<T>(read);
  const update = useCallback(
    (next: T) => {
      setValue(next);
      write(next);
    },
    [write],
  );
  return [value, update];
}

export function useOnClickOutside(
  ref: React.RefObject<HTMLElement | null>,
  handler: () => void,
  enabled = true,
): void {
  useEffect(() => {
    if (!enabled) return;
    const onPointerDown = (event: PointerEvent) => {
      const element = ref.current;
      if (element && !element.contains(event.target as Node)) handler();
    };
    document.addEventListener("pointerdown", onPointerDown);
    return () => document.removeEventListener("pointerdown", onPointerDown);
  }, [ref, handler, enabled]);
}

export function useNativeModal(open: boolean, onDismiss: () => void) {
  const ref = useRef<HTMLDialogElement>(null);
  const outsidePointer = useRef<number | null>(null);
  const [retained, setRetained] = useState(false);

  useLayoutEffect(() => {
    const dialog = ref.current;
    if (!dialog) return;
    if (open) {
      if (!dialog.open) dialog.showModal();
      delete dialog.dataset.closing;
      setRetained(true);
      return;
    }
    if (!dialog.open) return;

    outsidePointer.current = null;
    dialog.dataset.closing = "";
    const finish = () => {
      dialog.close();
      delete dialog.dataset.closing;
      setRetained(false);
    };
    const animations = dialog.getAnimations();
    if (animations.length === 0) {
      finish();
      return;
    }
    let cancelled = false;
    void Promise.allSettled(animations.map((animation) => animation.finished)).then(() => {
      if (!cancelled) finish();
    });
    return () => {
      cancelled = true;
    };
  }, [open]);

  const isBackdrop = (event: ReactPointerEvent<HTMLDialogElement>) => {
    const dialog = event.currentTarget;
    if (event.target !== dialog) return false;
    const { left, right, top, bottom } = dialog.getBoundingClientRect();
    const { clientX: x, clientY: y } = event;
    return x < left || x > right || y < top || y > bottom;
  };

  return {
    present: open || retained,
    dialogProps: {
      ref,
      onCancel(event: SyntheticEvent<HTMLDialogElement>) {
        event.preventDefault();
        if (open) onDismiss();
      },
      onPointerDown(event: ReactPointerEvent<HTMLDialogElement>) {
        outsidePointer.current =
          open && event.button === 0 && isBackdrop(event) ? event.pointerId : null;
      },
      onPointerUp(event: ReactPointerEvent<HTMLDialogElement>) {
        if (open && outsidePointer.current === event.pointerId && isBackdrop(event)) onDismiss();
        outsidePointer.current = null;
      },
      onPointerCancel() {
        outsidePointer.current = null;
      },
    },
  };
}
