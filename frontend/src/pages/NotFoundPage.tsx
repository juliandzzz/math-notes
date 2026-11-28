import { ArrowLeft, SearchX } from "lucide-react";
import { useDocumentTitle } from "../lib/hooks";
import { Link } from "../lib/router";

export function NotFoundPage() {
  useDocumentTitle("Not found");
  return (
    <div className="page-wrap page-enter">
      <div className="state-block">
        <SearchX aria-hidden size={26} className="text-ink-muted" />
        <h2>That page is not in the book</h2>
        <p>
          The URL may be mistyped, or the chapter may have moved. Check the contents or search the
          book.
        </p>
        <Link to="/" className="btn btn-primary">
          <ArrowLeft aria-hidden size={14} />
          Back to contents
        </Link>
      </div>
    </div>
  );
}
