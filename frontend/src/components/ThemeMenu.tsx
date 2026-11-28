import { Check, Monitor, Moon, Sun } from "lucide-react";
import { type MouseEvent, useId, useRef } from "react";
import { type ThemeMode, useTheme } from "../lib/theme";

const OPTIONS: { value: ThemeMode; label: string; icon: typeof Sun }[] = [
  { value: "system", label: "System", icon: Monitor },
  { value: "light", label: "Light", icon: Sun },
  { value: "dark", label: "Dark", icon: Moon },
];

/**
 * One icon button showing the chosen mode; the three choices live in a native popover, so
 * the bar spends 32 px on the theme instead of a three-segment switch. The choices are a
 * radio group: arrow keys move between them and the popover stays open, a pointer click
 * picks one and closes it.
 */
export function ThemeMenu() {
  const { mode, resolved, setMode } = useTheme();
  const panelId = useId();
  const panel = useRef<HTMLDivElement>(null);
  const current = OPTIONS.find((option) => option.value === mode) ?? OPTIONS[0];
  const CurrentIcon = current.icon;
  const summary = mode === "system" ? `System (${resolved})` : current.label;

  // Keyboard selection also fires click, with detail 0; only a real pointer click closes.
  const closeAfterPointerPick = (event: MouseEvent) => {
    if (event.detail > 0) panel.current?.hidePopover();
  };

  return (
    <>
      <button
        type="button"
        className="icon-button"
        popoverTarget={panelId}
        aria-label={`Color theme: ${summary}`}
        title={`Theme: ${summary}`}
      >
        <CurrentIcon aria-hidden size={17} />
      </button>
      <div id={panelId} ref={panel} popover="auto" className="theme-menu">
        <fieldset>
          <legend className="theme-menu-legend">Theme</legend>
          {OPTIONS.map((option) => {
            const Icon = option.icon;
            return (
              <label key={option.value} className="theme-menu-option">
                <input
                  type="radio"
                  name="color-theme"
                  value={option.value}
                  checked={mode === option.value}
                  onChange={() => setMode(option.value)}
                  onClick={closeAfterPointerPick}
                  className="sr-only"
                />
                <Icon aria-hidden size={15} />
                <span className="flex-1">{option.label}</span>
                {option.value === "system" ? (
                  <span className="theme-menu-note">{resolved}</span>
                ) : null}
                <Check aria-hidden size={14} className="theme-menu-check" />
              </label>
            );
          })}
        </fieldset>
      </div>
    </>
  );
}
