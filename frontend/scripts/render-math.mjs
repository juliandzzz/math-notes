import crypto from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";

const FRONTEND_DIR = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const FONT_URL = "/static/mathjax-fonts";
const RENDER_CONFIG_VERSION = "mathjax-chtml-v2";
const MATH_RE = /<math\b[^>]*>[\s\S]*?<\/math>/g;

function decodeXmlEntities(text) {
  return text
    .replaceAll("&lt;", "<")
    .replaceAll("&gt;", ">")
    .replaceAll("&quot;", '"')
    .replaceAll("&apos;", "'")
    .replaceAll("&#39;", "'")
    .replace(/&#x([0-9a-fA-F]+);/g, (_, hex) => String.fromCodePoint(Number.parseInt(hex, 16)))
    .replace(/&#([0-9]+);/g, (_, dec) => String.fromCodePoint(Number.parseInt(dec, 10)))
    .replaceAll("&amp;", "&");
}

function escapeAttr(text) {
  return text
    .replaceAll("&", "&amp;")
    .replaceAll('"', "&quot;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;");
}

/** Count direct <mtd> cells in the first <mtr> of an <mtable>, respecting nested tables. */
function countFirstRowColumns(mml, startIndex) {
  const tagRe = /<(\/?)([a-zA-Z][a-zA-Z0-9:-]*)\b[^>]*?(\/?)>/g;
  tagRe.lastIndex = startIndex;
  let tableDepth = 1;
  let inFirstRow = false;
  let cols = 0;
  for (let m = tagRe.exec(mml); m !== null; m = tagRe.exec(mml)) {
    const closing = m[1] === "/";
    const tag = m[2];
    const selfClosing = m[3] === "/";
    if (tag === "mtable" && !selfClosing) {
      tableDepth += closing ? -1 : 1;
      if (tableDepth === 0) break;
      continue;
    }
    if (tableDepth !== 1) continue;
    if (tag === "mtr" || tag === "mlabeledtr") {
      if (!closing && !inFirstRow) {
        inFirstRow = true;
      } else if (closing && inFirstRow) {
        break;
      }
      continue;
    }
    if (inFirstRow && !closing && tag === "mtd") {
      cols++;
    }
  }
  return cols;
}

/** Convert Typst 0.15.1 HTML-in-MathML, fenced <mrow> TeX class, and mtable classes. */
function normalizeTypstMathML(raw, isBlock) {
  // 1. Typst can emit <code> inside <math> for inline code tokens such as `op`.
  let s = raw.replace(
    /<code\b[^>]*>([\s\S]*?)<\/code>/g,
    '<mtext mathvariant="monospace">$1</mtext>',
  );
  // 2. Typst wraps parenthesized/bracketed expressions as <mrow><mo>(</mo>...</mo></mrow>.
  // MathJax classifies fenced <mrow> as TeX INNER (adding a thin space in `f(x)` and `O(n)`).
  // Marking them ORD restores standard TeX spacing while preserving delimiter stretching.
  s = s.replace(/<mrow>(?=<mo\b)/g, '<mrow data-mjx-texclass="ORD">');
  // 3. Translate Typst CSS-driven mtable classes to standard MathML attributes.
  return s.replace(/<mtable\s+class="([^"]+)">/g, (full, cls, offset) => {
    const classes = new Set(cls.split(/\s+/));
    if (classes.has("aligned")) {
      const cols = Math.max(countFirstRowColumns(s, offset + full.length), 2);
      const align = Array.from({ length: cols }, (_, i) => (i % 2 === 0 ? "right" : "left")).join(
        " ",
      );
      const ds = isBlock ? ' displaystyle="true"' : "";
      return `<mtable class="${cls}"${ds} columnalign="${align}" columnspacing="0em" rowspacing="0.5em">`;
    }
    if (classes.has("cases")) {
      return `<mtable class="${cls}" columnalign="left" columnspacing="1em" rowspacing="0.25em">`;
    }
    if (classes.has("multiline-equation")) {
      const align = isBlock ? "" : ' columnalign="left"';
      const ds = isBlock ? ' displaystyle="true"' : "";
      return `<mtable class="${cls}"${ds}${align} rowspacing="0.5em">`;
    }
    return full;
  });
}

/** Build readable plain text from MathML for clipboard copy. */
function extractFormulaText(mml) {
  const root = { tag: "root", parts: [] };
  const stack = [root];
  const tokenRe = /<(\/?)([a-zA-Z][a-zA-Z0-9:-]*)\b[^>]*?(\/?)>|([^<]+)/g;
  for (let m = tokenRe.exec(mml); m !== null; m = tokenRe.exec(mml)) {
    if (m[4] !== undefined) {
      stack[stack.length - 1].parts.push(decodeXmlEntities(m[4]));
      continue;
    }
    const closing = m[1] === "/";
    const tag = m[2];
    const selfClosing = m[3] === "/";
    if (selfClosing) {
      if (tag === "mspace") stack[stack.length - 1].parts.push(" ");
      continue;
    }
    if (!closing) {
      stack.push({ tag, parts: [] });
      continue;
    }
    if (stack.length <= 1) continue;
    const node = stack.pop();
    const parent = stack[stack.length - 1];
    const [base, script, upper] = node.parts;
    let text;
    if (node.tag === "annotation" || node.tag === "annotation-xml") {
      text = "";
    } else if (node.tag === "mspace") {
      text = " ";
    } else if (base && script) {
      switch (node.tag) {
        case "mfrac":
          text = `(${base})/(${script})`;
          break;
        case "mroot":
          text = `root(${base}, ${script})`;
          break;
        case "msup":
          text = `${base}^(${script})`;
          break;
        case "msub":
        case "munder":
          text = `${base}_(${script})`;
          break;
        case "mover":
          text = `over(${base}, ${script})`;
          break;
        case "msubsup":
        case "munderover":
          text = upper ? `${base}_(${script})^(${upper})` : `${base}_(${script})`;
          break;
        default:
          text = node.parts.join("");
      }
    } else {
      switch (node.tag) {
        case "msqrt":
          text = `sqrt(${node.parts.join("")})`;
          break;
        case "mtr":
        case "mlabeledtr":
          text = node.parts.join("  ");
          break;
        case "mtable":
          text = node.parts.join("\n");
          break;
        default:
          text = node.parts.join("");
      }
    }
    parent.parts.push(text);
  }
  return root.parts.join("").trim();
}

/** Parse MathJax CHTML stylesheet into deduplicable CSS blocks (ordered map). */
function mergeCssBlocks(target, cssText) {
  const blockRe = /([^{}]+?)\{([^{}]*)\}/g;
  for (let m = blockRe.exec(cssText); m !== null; m = blockRe.exec(cssText)) {
    const header = m[1].trim();
    const body = m[2].trim();
    if (!header || !body) continue;
    if (header === "@font-face") {
      // Deduplicate @font-face by its exact body (unique per font-family + unicode-range).
      const key = `@font-face::${body}`;
      target[key] = `@font-face {\n  ${body}\n}`;
    } else {
      target[header] = `${header} {\n  ${body}\n}`;
    }
  }
}

/** Verify every rendered <mjx-c class="mjx-cHEX VARIANT"> has a CSS rule in the stylesheet. */
function verifyGlyphCssCoverage(renderedValues, cssText) {
  const missing = [];
  const checked = new Set();
  const re = /<mjx-c\s+class="([^"]+)"/g;
  for (const html of renderedValues) {
    re.lastIndex = 0;
    for (let m = re.exec(html); m !== null; m = re.exec(html)) {
      const cls = m[1].trim();
      if (checked.has(cls)) continue;
      checked.add(cls);
      const parts = cls.split(/\s+/);
      const charCls = parts[0];
      const variant = parts[1];
      // Check char metric selector: either `.mjx-cHEX.VARIANT` or `.mjx-cHEX` (default NCM-N).
      const selector = variant ? `mjx-c.${charCls}.${variant}` : `mjx-c.${charCls}`;
      if (!cssText.includes(selector)) {
        missing.push(selector);
      }
      if (variant && !cssText.includes(`.${variant}`)) {
        missing.push(`.${variant}`);
      }
    }
  }
  if (missing.length > 0) {
    throw new Error(
      `Missing ${missing.length} MathJax CHTML CSS rule(s), e.g. ${missing.slice(0, 8).join(", ")}`,
    );
  }
}

async function runWorker() {
  const { items, mjxEntry } = workerData;
  const { default: MathJax } = await import(mjxEntry);
  await MathJax.init({
    loader: { load: ["input/mml", "output/chtml"] },
    chtml: { fontURL: FONT_URL, adaptiveCSS: true, displayOverflow: "overflow" },
  });
  const results = new Array(items.length);
  for (let i = 0; i < items.length; i++) {
    const { hash, normalized, isBlock, mathText } = items[i];
    const node = await MathJax.mathml2chtmlPromise(normalized, { display: isBlock });
    const rawHtml = MathJax.startup.adaptor.outerHTML(node);
    if (rawHtml.includes("mjx-merror")) {
      throw new Error(`MathJax emitted merror for formula: ${normalized.slice(0, 200)}`);
    }
    const withCopyAttr = rawHtml.replace(
      /^<mjx-container\b/,
      `<mjx-container data-math-text="${escapeAttr(mathText)}"`,
    );
    results[i] = [hash, withCopyAttr];
  }
  const css = MathJax.startup.adaptor.textContent(MathJax.chtmlStylesheet());
  parentPort.postMessage({ results, css });
}

function parseArgs(argv) {
  const opts = {
    dataDir: "build/web-data",
    cacheDir: "build/math-cache",
    workers: Math.min(os.availableParallelism(), 8),
  };
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--data-dir") opts.dataDir = argv[++i];
    else if (argv[i] === "--cache-dir") opts.cacheDir = argv[++i];
    else if (argv[i] === "--workers") opts.workers = Number.parseInt(argv[++i], 10);
    else throw new Error(`Unknown argument: ${argv[i]}`);
  }
  return opts;
}

function walkFiles(dir, ext) {
  const out = [];
  if (!fs.existsSync(dir)) return out;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) out.push(...walkFiles(full, ext));
    else if (entry.name.endsWith(ext)) out.push(full);
  }
  return out.sort();
}

function wrapBlockEquation(html) {
  return `<div class="reading-math-wrap" tabindex="0" role="region" aria-label="Equation"><div class="reading-math-inner">${html}</div></div>`;
}

async function runMain() {
  const t0 = performance.now();
  const opts = parseArgs(process.argv.slice(2));
  const mjxPkg = JSON.parse(
    fs.readFileSync(path.join(FRONTEND_DIR, "node_modules", "mathjax", "package.json"), "utf8"),
  );
  const cacheVersion = `${RENDER_CONFIG_VERSION}:${mjxPkg.version}:${FONT_URL}`;
  const cachePath = path.join(opts.cacheDir, "mathjax-chtml-v2.json");

  let cache = {};
  let cssRules = {};
  if (fs.existsSync(cachePath)) {
    try {
      const parsed = JSON.parse(fs.readFileSync(cachePath, "utf8"));
      if (
        parsed &&
        parsed.version === cacheVersion &&
        typeof parsed.entries === "object" &&
        typeof parsed.cssRules === "object"
      ) {
        cache = parsed.entries;
        cssRules = parsed.cssRules;
      }
    } catch {
      cache = {};
      cssRules = {};
    }
  }

  const pageFiles = walkFiles(path.join(opts.dataDir, "pages"), ".html");
  const refFiles = walkFiles(path.join(opts.dataDir, "refs"), ".json");
  const pageTexts = pageFiles.map((file) => fs.readFileSync(file, "utf8"));
  const refDocs = refFiles.map((file) => JSON.parse(fs.readFileSync(file, "utf8")));

  // Collect all unique formulas across pages and ref previews.
  const formulaMeta = new Map();
  let totalOccurrences = 0;
  const collectFromHtml = (html) => {
    MATH_RE.lastIndex = 0;
    for (let m = MATH_RE.exec(html); m !== null; m = MATH_RE.exec(html)) {
      totalOccurrences++;
      const raw = m[0];
      if (formulaMeta.has(raw)) continue;
      const isBlock = /display="block"/.test(raw.slice(0, 48));
      const normalized = normalizeTypstMathML(raw, isBlock);
      const hash = crypto.createHash("sha256").update(normalized).digest("base64url").slice(0, 22);
      formulaMeta.set(raw, { hash, normalized, isBlock });
    }
  };
  for (const html of pageTexts) collectFromHtml(html);
  for (const ref of refDocs) {
    if (typeof ref.preview_html === "string") collectFromHtml(ref.preview_html);
  }

  // Deduplicate uncached formulas by normalized hash.
  const uncachedByHash = new Map();
  let cacheHits = 0;
  for (const meta of formulaMeta.values()) {
    if (Object.hasOwn(cache, meta.hash)) {
      cacheHits++;
    } else if (!uncachedByHash.has(meta.hash)) {
      uncachedByHash.set(meta.hash, {
        ...meta,
        mathText: extractFormulaText(meta.normalized),
      });
    }
  }

  const uncached = Array.from(uncachedByHash.values());
  const usedWorkers =
    uncached.length === 0
      ? 0
      : Math.max(1, Math.min(opts.workers, Math.ceil(uncached.length / 250)));

  if (uncached.length > 0) {
    const mjxEntry = path.join(FRONTEND_DIR, "node_modules", "mathjax", "node-main.mjs");
    const chunkSize = Math.ceil(uncached.length / usedWorkers);
    const workerPromises = [];
    for (let w = 0; w < usedWorkers; w++) {
      const slice = uncached.slice(w * chunkSize, (w + 1) * chunkSize);
      if (slice.length === 0) continue;
      workerPromises.push(
        new Promise((resolve, reject) => {
          const worker = new Worker(new URL(import.meta.url), {
            workerData: { items: slice, mjxEntry },
          });
          worker.on("message", resolve);
          worker.on("error", reject);
          worker.on("exit", (code) => {
            if (code !== 0) reject(new Error(`MathJax worker exited with code ${code}`));
          });
        }),
      );
    }
    const batches = await Promise.all(workerPromises);
    for (const batch of batches) {
      for (const [hash, html] of batch.results) {
        cache[hash] = html;
      }
      mergeCssBlocks(cssRules, batch.css);
    }
    fs.mkdirSync(opts.cacheDir, { recursive: true });
    const tmpPath = `${cachePath}.${process.pid}.tmp`;
    fs.writeFileSync(
      tmpPath,
      JSON.stringify({ version: cacheVersion, entries: cache, cssRules }),
      "utf8",
    );
    fs.renameSync(tmpPath, cachePath);
  }

  // Emit exact adaptive MathJax CHTML stylesheet to build/web-data/typst.css.
  const orderedCss = [
    "/* Generated at build time by frontend/scripts/render-math.mjs (MathJax v4 CHTML). */",
    ...Object.keys(cssRules)
      .filter((k) => !k.startsWith("@font-face::"))
      .map((k) => cssRules[k]),
    ...Object.keys(cssRules)
      .filter((k) => k.startsWith("@font-face::"))
      .sort()
      .map((k) => cssRules[k]),
  ].join("\n\n");
  const usedRendered = Array.from(formulaMeta.values(), (m) => cache[m.hash]);
  verifyGlyphCssCoverage(usedRendered, orderedCss);
  fs.writeFileSync(path.join(opts.dataDir, "typst.css"), `${orderedCss}\n`, "utf8");

  // Rewrite pages/*.html and refs/*.json.
  for (let i = 0; i < pageFiles.length; i++) {
    const replaced = pageTexts[i].replace(MATH_RE, (raw) => {
      const meta = formulaMeta.get(raw);
      const rendered = cache[meta.hash];
      return meta.isBlock ? wrapBlockEquation(rendered) : rendered;
    });
    if (/<math\b/i.test(replaced)) {
      throw new Error(`Leftover <math> tag in page ${pageFiles[i]}`);
    }
    fs.writeFileSync(pageFiles[i], replaced, "utf8");
  }

  for (let i = 0; i < refFiles.length; i++) {
    const doc = refDocs[i];
    if (typeof doc.preview_html !== "string") continue;
    const replaced = doc.preview_html.replace(MATH_RE, (raw) => {
      const meta = formulaMeta.get(raw);
      return cache[meta.hash];
    });
    if (/<math\b/i.test(replaced)) {
      throw new Error(`Leftover <math> tag in ref ${refFiles[i]}`);
    }
    doc.preview_html = replaced;
    fs.writeFileSync(refFiles[i], JSON.stringify(doc), "utf8");
  }

  // Fold math renderer version and CSS hash into manifest.json build_id.
  const manifestPath = path.join(opts.dataDir, "manifest.json");
  if (fs.existsSync(manifestPath)) {
    const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
    const hasher = crypto.createHash("sha256");
    hasher.update(String(manifest.build_id ?? ""));
    hasher.update("\0");
    hasher.update(cacheVersion);
    hasher.update("\0");
    hasher.update(orderedCss);
    manifest.build_id = hasher.digest("hex").slice(0, 16);
    fs.writeFileSync(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`, "utf8");
  }

  const ms = Math.round(performance.now() - t0);
  process.stdout.write(
    `${JSON.stringify({
      pages: pageFiles.length,
      refs: refFiles.length,
      totalOccurrences,
      uniqueFormulas: formulaMeta.size,
      cacheHits,
      rendered: uncached.length,
      workers: usedWorkers,
      cssBytes: orderedCss.length,
      ms,
    })}\n`,
  );
}

if (isMainThread) {
  await runMain();
} else {
  await runWorker();
}
