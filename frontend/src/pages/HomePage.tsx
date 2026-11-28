import { useState } from "react";
import { ErrorBlock, LoadingBlock } from "../components/States";
import { loadManifest } from "../lib/api";
import { useDocumentTitle, useQuery } from "../lib/hooks";
import { Link } from "../lib/router";
import { storage } from "../lib/storage";

export function HomePage() {
  const manifestQuery = useQuery("manifest", loadManifest);
  const [lastPage] = useState(() => storage.lastPage());
  useDocumentTitle(null);

  if (!manifestQuery.data) {
    return (
      <div className="book-contents">
        {manifestQuery.error ? (
          <ErrorBlock
            title="Could not load the contents"
            message={manifestQuery.error.message}
            onRetry={manifestQuery.retry}
          />
        ) : (
          <LoadingBlock label="Loading contents…" />
        )}
      </div>
    );
  }

  const { title, subtitle, preface, parts } = manifestQuery.data;
  const lastOpened = [preface, ...parts.flatMap((part) => part.pages)].find(
    (page) => page.slug === lastPage?.slug,
  );

  return (
    <div className="book-contents page-enter">
      <header className="book-title-page">
        <h1>{title}</h1>
        <p>{subtitle}</p>
      </header>

      {lastOpened ? (
        <p className="book-last-opened">
          <span>Last opened</span>
          <Link to={`/read/${lastOpened.slug}`}>{lastOpened.title}</Link>
        </p>
      ) : null}

      <nav aria-labelledby="book-contents-title">
        <div className="book-contents-head">
          <h2 id="book-contents-title">Contents</h2>
          <a href="/downloads/math-notes.pdf">PDF edition</a>
        </div>
        <ul className="book-contents-list">
          <li>
            <Link to={`/read/${preface.slug}`}>
              <span aria-hidden="true" />
              <span>{preface.title}</span>
            </Link>
          </li>
          {parts.map((part) => (
            <li key={part.id}>
              <Link to={`/read/${part.pages[0].slug}`}>
                <span className="book-part-number">
                  <span className="sr-only">Part </span>
                  {part.number}
                </span>
                <span>{part.title}</span>
              </Link>
            </li>
          ))}
        </ul>
      </nav>
    </div>
  );
}
