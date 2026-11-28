import { LoaderCircle } from "lucide-react";
import { useState } from "react";
import { loadRef } from "../../lib/api";
import { useNavigate } from "../../lib/router";

export function BookRefs({ labels }: { labels: string[] }) {
  const navigate = useNavigate();
  const [busy, setBusy] = useState<string | null>(null);
  const [error, setError] = useState<string | null>(null);

  if (labels.length === 0) return null;

  const open = async (label: string) => {
    setBusy(label);
    setError(null);
    try {
      const ref = await loadRef(label);
      navigate(ref.href);
    } catch {
      setError(`Could not resolve ${label}.`);
    }
    setBusy(null);
  };

  return (
    <div>
      <fieldset className="book-ref-list">
        <legend className="sr-only">Referenced in the textbook</legend>
        {labels.map((label) => (
          <button
            key={label}
            type="button"
            className="book-ref"
            title={`Jump to ${label}`}
            onClick={() => void open(label)}
            disabled={busy !== null}
          >
            {busy === label ? <LoaderCircle className="spinner mr-1 inline" size={9} /> : null}
            {label}
          </button>
        ))}
      </fieldset>
      {error ? (
        <p className="mt-1 text-[0.6875rem] text-warn" role="alert">
          {error}
        </p>
      ) : null}
    </div>
  );
}
