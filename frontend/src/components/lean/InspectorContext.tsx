import { createContext, type ReactNode, useCallback, useContext, useMemo, useState } from "react";

export type InspectorTarget =
  | { kind: "label"; value: string }
  | { kind: "decl"; value: string }
  | { kind: "region"; value: string; file: string; region: string };

interface InspectorState {
  open: boolean;
  stack: InspectorTarget[];
  index: number;
}

interface InspectorValue extends InspectorState {
  target: InspectorTarget | null;
  openLabel: (label: string) => void;
  openDecl: (name: string) => void;
  openRegion: (file: string, region: string) => void;
  back: () => void;
  forward: () => void;
  close: () => void;
  setOpen: (open: boolean) => void;
}

const InspectorContext = createContext<InspectorValue | null>(null);

function sameTarget(a: InspectorTarget | undefined, b: InspectorTarget): boolean {
  if (!a || a.kind !== b.kind) return false;
  if (a.kind === "region" && b.kind === "region") {
    return a.file === b.file && a.region === b.region;
  }
  return a.value === b.value;
}

function pushTarget(state: InspectorState, target: InspectorTarget): InspectorState {
  if (sameTarget(state.stack[state.index], target)) return { ...state, open: true };
  const stack = [...state.stack.slice(0, state.index + 1), target].slice(-60);
  return { open: true, stack, index: stack.length - 1 };
}

export function InspectorProvider({ children }: { children: ReactNode }) {
  const [state, setState] = useState<InspectorState>(() => ({
    open: false,
    stack: [],
    index: -1,
  }));

  const openLabel = useCallback((label: string) => {
    setState((previous) => pushTarget(previous, { kind: "label", value: label }));
  }, []);

  const openDecl = useCallback((name: string) => {
    setState((previous) => pushTarget(previous, { kind: "decl", value: name }));
  }, []);

  const openRegion = useCallback((file: string, region: string) => {
    setState((previous) =>
      pushTarget(previous, { kind: "region", value: `${file}#${region}`, file, region }),
    );
  }, []);

  const back = useCallback(() => {
    setState((previous) =>
      previous.index > 0 ? { ...previous, index: previous.index - 1 } : previous,
    );
  }, []);

  const forward = useCallback(() => {
    setState((previous) =>
      previous.index >= 0 && previous.index < previous.stack.length - 1
        ? { ...previous, index: previous.index + 1 }
        : previous,
    );
  }, []);

  const close = useCallback(() => setState((previous) => ({ ...previous, open: false })), []);
  const setOpen = useCallback(
    (open: boolean) => setState((previous) => ({ ...previous, open })),
    [],
  );

  const value = useMemo<InspectorValue>(
    () => ({
      ...state,
      target: state.stack[state.index] ?? null,
      openLabel,
      openDecl,
      openRegion,
      back,
      forward,
      close,
      setOpen,
    }),
    [state, openLabel, openDecl, openRegion, back, forward, close, setOpen],
  );

  return <InspectorContext.Provider value={value}>{children}</InspectorContext.Provider>;
}

export function useInspector(): InspectorValue {
  const value = useContext(InspectorContext);
  if (!value) throw new Error("useInspector must be used inside InspectorProvider");
  return value;
}
