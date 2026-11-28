import { Minus, Plus, X } from "lucide-react";
import { useId } from "react";
import { useNativeModal } from "../lib/hooks";
import type { ThemeMode } from "../lib/theme";
import { useTheme } from "../lib/theme";

export function ReaderSettings({
  open,
  onClose,
  fontSize,
  onFontSize,
}: {
  open: boolean;
  onClose: () => void;
  fontSize: number;
  onFontSize: (value: number) => void;
}) {
  const { dialogProps } = useNativeModal(open, onClose);
  const titleId = useId();
  const { mode, setMode, resolved } = useTheme();
  const clamp = (value: number) => Math.min(24, Math.max(15, value));

  return (
    <dialog {...dialogProps} className="modal settings-dialog" aria-labelledby={titleId}>
      <div className="search-top">
        <h1 id={titleId}>Reading settings</h1>
        <button
          type="button"
          className="icon-button search-close"
          onClick={onClose}
          aria-label="Close reading settings"
        >
          <X aria-hidden size={15} />
        </button>
      </div>
      <div className="settings-body">
        <div className="settings-group">
          <div className="settings-label">
            <span id="font-size-label">Type size</span>
            <output htmlFor="reader-font-size">{fontSize}px</output>
          </div>
          <div className="font-stepper">
            <button
              type="button"
              className="icon-button"
              onClick={() => onFontSize(clamp(fontSize - 1))}
              aria-label="Decrease type size"
            >
              <Minus aria-hidden size={14} />
            </button>
            <input
              id="reader-font-size"
              type="range"
              min={15}
              max={24}
              step={1}
              value={fontSize}
              aria-labelledby="font-size-label"
              onChange={(event) => onFontSize(clamp(Number(event.target.value)))}
            />
            <button
              type="button"
              className="icon-button"
              onClick={() => onFontSize(clamp(fontSize + 1))}
              aria-label="Increase type size"
            >
              <Plus aria-hidden size={14} />
            </button>
          </div>
        </div>

        <fieldset className="settings-group">
          <legend className="settings-label">
            Appearance
            <span className="text-[0.6875rem] font-normal text-ink-muted">
              System is currently {resolved}
            </span>
          </legend>
          <div className="radio-cards">
            {(
              [
                ["system", "System"],
                ["light", "Light"],
                ["dark", "Dark"],
              ] as [ThemeMode, string][]
            ).map(([value, label]) => (
              <label key={value} className="radio-card">
                <input
                  type="radio"
                  name="settings-theme"
                  value={value}
                  checked={mode === value}
                  onChange={() => setMode(value)}
                  className="sr-only"
                />
                {label}
              </label>
            ))}
          </div>
        </fieldset>

        <p className="text-[0.6875rem] leading-relaxed text-ink-muted">
          Type size is remembered on this device. Diagrams adapt to the active color scheme.
        </p>
      </div>
    </dialog>
  );
}
