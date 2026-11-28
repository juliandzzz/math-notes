type ActiveHeading = Readonly<{ slug: string; id: string }>;

export function createActiveHeadingStore() {
  let active: ActiveHeading | null = null;
  const listeners = new Set<() => void>();

  return {
    getSnapshot: () => active,
    subscribe(listener: () => void) {
      listeners.add(listener);
      return () => {
        listeners.delete(listener);
      };
    },
    publish(slug: string, id: string) {
      if (active?.slug === slug && active.id === id) return;
      active = { slug, id };
      for (const listener of listeners) listener();
    },
  };
}

export type ActiveHeadingStore = ReturnType<typeof createActiveHeadingStore>;
