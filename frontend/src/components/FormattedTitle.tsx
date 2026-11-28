import { parseInlineTitleParts } from "../lib/utils";

export function FormattedTitle({ text }: { text: string }) {
  const parts = parseInlineTitleParts(text);
  return (
    <>
      {parts.map((part, index) =>
        part.kind === "code" ? (
          <code key={index} className="inline-title-code">
            {part.value}
          </code>
        ) : (
          <span key={index}>{part.value}</span>
        ),
      )}
    </>
  );
}
