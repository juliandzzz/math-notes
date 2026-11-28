#!/usr/bin/env python3
"""Build all tikz-cd / TikZ diagrams in notes/common/diagram/tex/ into build/diagram/.

Compiles all diagrams in a single pdflatex invocation using standalone[multi],
generates build/diagram/index.typ for multi-page PDF embedding in Typst (which
deduplicates embedded fonts across the entire book), and exports every page of
build/diagram/all.pdf as a standalone SVG under build/diagram/svg/ for the HTML
edition.

SVG export uses pdftocairo when it is installed (poppler, the usual case on
Linux) and falls back to PyMuPDF (fitz) otherwise (the usual case on macOS, where
poppler is not part of the base system). Both produce one SVG per diagram, named
after the diagram source stem. Any page-sized opaque white background rectangle is
dropped so the figure sits on a transparent background; the strokes and fills
themselves stay black, which is what a dark reader theme inverts with a CSS filter.

Requires only the Python standard library for the PDF build; SVG export needs
either pdftocairo or PyMuPDF and is skipped with a warning when neither is
available (the PDF book does not depend on it).
"""
import glob
import os
import re
import shutil
import subprocess
import sys
import time

# A double quote, kept as a name so the tag/attribute parsing below and the
# pdflatex shell command can quote without escape sequences.
_QUOTE = chr(34)
_RECT_RE = re.compile(r"<rect\b[^>]*?/>")
_WHITE_FILLS = {"rgb(255,255,255)", "rgb(100%,100%,100%)", "#ffffff", "#fff", "white"}


def _diagram_names(tex_files):
    """Diagram stems in page order; page N of all.pdf is names[N - 1]."""
    return [os.path.basename(f)[:-4] for f in tex_files]


def _svg_tool():
    """The available PDF-to-SVG backend, or None."""
    if shutil.which("pdftocairo"):
        return "pdftocairo"
    try:
        import fitz  # noqa: F401  (PyMuPDF)

        return "fitz"
    except ImportError:
        return None


def _attrs(tag):
    """Attributes of a single start tag; values never contain a quote here."""
    parts = tag.split(_QUOTE)
    out = {}
    for i in range(1, len(parts) - 1, 2):
        name = parts[i - 1].strip().split()[-1]
        out[name] = parts[i + 1]
    return out


def _number(value):
    """Length attribute to float, ignoring a unit suffix."""
    return float(re.sub(r"[^0-9.eE+-]", "", value))


def _svg_page_size(svg):
    """(width, height) of the drawing surface, from the viewBox if present."""
    start = svg.find("<svg")
    if start < 0:
        return None
    attrs = _attrs(svg[start:svg.find(">", start) + 1])
    box = attrs.get("viewBox")
    if box:
        parts = box.replace(",", " ").split()
        if len(parts) == 4:
            try:
                return float(parts[2]), float(parts[3])
            except ValueError:
                pass
    try:
        return _number(attrs["width"]), _number(attrs["height"])
    except (KeyError, ValueError):
        return None


def _is_page_background(rect, page_size):
    """True for a white rectangle that covers the whole drawing surface."""
    attrs = _attrs(rect)
    if attrs.get("fill", "").strip().lower() not in _WHITE_FILLS:
        return False
    try:
        width = _number(attrs["width"])
        height = _number(attrs["height"])
    except (KeyError, ValueError):
        return False
    page_width, page_height = page_size
    return abs(width - page_width) <= 1e-3 and abs(height - page_height) <= 1e-3


def _clean_svg(svg):
    """Drop the page-sized white background rect, keeping authored fills."""
    page_size = _svg_page_size(svg)
    if page_size is None:
        return svg

    def keep(match):
        return "" if _is_page_background(match.group(0), page_size) else match.group(0)

    return _RECT_RE.sub(keep, svg)


def _export_with_pdftocairo(all_pdf, names, svg_dir):
    for page, name in enumerate(names, start=1):
        out = os.path.join(svg_dir, name + ".svg")
        subprocess.run(
            ["pdftocairo", "-svg", "-f", str(page), "-l", str(page), all_pdf, out],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )


def _export_with_fitz(all_pdf, names, svg_dir):
    import fitz

    doc = fitz.open(all_pdf)
    try:
        if doc.page_count != len(names):
            raise RuntimeError(
                "diagrams: " + all_pdf + " has " + str(doc.page_count) + " pages but " + str(len(names)) + " sources"
            )
        for index, name in enumerate(names):
            svg = doc[index].get_svg_image(text_as_path=True)
            with open(os.path.join(svg_dir, name + ".svg"), "w", encoding="utf-8") as out:
                out.write(_clean_svg(svg))
    finally:
        doc.close()


def export_svgs(all_pdf, names, svg_dir, force=False):
    """Export every page of all.pdf to svg_dir/<name>.svg, incrementally."""
    os.makedirs(svg_dir, exist_ok=True)
    expected = [os.path.join(svg_dir, name + ".svg") for name in names]

    if not force and os.path.exists(all_pdf):
        pdf_mtime = os.path.getmtime(all_pdf)
        if all(os.path.exists(p) and os.path.getmtime(p) >= pdf_mtime for p in expected):
            print("diagrams: " + str(len(names)) + " svg up to date")
            return

    tool = _svg_tool()
    if tool is None:
        print(
            "diagrams: neither pdftocairo nor PyMuPDF is available; skipping SVG export",
            file=sys.stderr,
        )
        return

    t0 = time.time()
    if tool == "pdftocairo":
        _export_with_pdftocairo(all_pdf, names, svg_dir)
    else:
        _export_with_fitz(all_pdf, names, svg_dir)

    # pdftocairo writes the page background unconditionally; PyMuPDF does not.
    # Normalise both backends so every SVG has a transparent background.
    for path in expected:
        with open(path, "r", encoding="utf-8") as src:
            svg = src.read()
        cleaned = _clean_svg(svg)
        if cleaned != svg:
            with open(path, "w", encoding="utf-8") as out:
                out.write(cleaned)

    print("diagrams: exported " + str(len(names)) + " svg via " + tool + " in " + f"{time.time() - t0:.2f}s")


def main():
    force_svg = "--svg" in sys.argv[1:]
    root = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
    src_dir = os.path.join(root, "notes/common/diagram/tex")
    out_dir = os.path.join(root, "build/diagram")
    svg_dir = os.path.join(out_dir, "svg")
    os.makedirs(out_dir, exist_ok=True)

    tex_files = sorted(glob.glob(os.path.join(src_dir, "*.tex")))
    if not tex_files:
        print("diagrams: no .tex files found", file=sys.stderr)
        return

    names = _diagram_names(tex_files)
    all_pdf = os.path.join(out_dir, "all.pdf")
    index_typ = os.path.join(out_dir, "index.typ")

    # Incremental check:
    if os.path.exists(all_pdf) and os.path.exists(index_typ):
        all_pdf_mtime = os.path.getmtime(all_pdf)
        stale = [f for f in tex_files if os.path.getmtime(f) > all_pdf_mtime]
        if not stale:
            print("diagrams: " + str(len(tex_files)) + " up to date")
            export_svgs(all_pdf, names, svg_dir, force=force_svg)
            return

    t0 = time.time()
    all_tex_path = os.path.join(out_dir, "all.tex")
    with open(all_tex_path, "w", encoding="utf-8") as out:
        out.write(r"""\documentclass[multi={tikzcd,tikzpicture},border=2pt,11pt]{standalone}
\usepackage{amsmath}
\usepackage{amssymb}
\usepackage{tikz}
\usepackage{tikz-cd}
\usetikzlibrary{calc}
\begin{document}
""")
        for f in tex_files:
            name = os.path.basename(f)[:-4]
            with open(f, "r", encoding="utf-8") as src:
                lines = src.readlines()
            body = []
            in_doc = False
            for line in lines:
                if r"\begin{document}" in line:
                    in_doc = True
                    continue
                if r"\end{document}" in line:
                    in_doc = False
                    continue
                if in_doc:
                    body.append(line)
            out.write("% === " + name + " ===\n")
            out.write("".join(body))
            out.write("\n")
        out.write(r"\end{document}" + "\n")

    log_path = os.path.join(out_dir, "all.log")
    cmd = "pdflatex -halt-on-error -interaction=nonstopmode -output-directory=" + _QUOTE + out_dir + _QUOTE + " -jobname=all " + _QUOTE + all_tex_path + _QUOTE + " >" + _QUOTE + log_path + _QUOTE + " 2>&1"
    res = os.system(cmd)
    if res != 0:
        print("diagrams: pdflatex compilation failed!", file=sys.stderr)
        if os.path.exists(log_path):
            with open(log_path, "r", encoding="utf-8", errors="replace") as log_f:
                lines = log_f.readlines()
            err_lines = [l for l in lines if l.startswith("!")]
            if err_lines:
                print("".join(lines[max(0, lines.index(err_lines[0])-1):min(len(lines), lines.index(err_lines[0])+15)]), file=sys.stderr)
            else:
                print("".join(lines[-20:]), file=sys.stderr)
        sys.exit(1)

    with open(index_typ, "w", encoding="utf-8") as out:
        out.write("// Autogenerated diagram page index\n#let diagram-pages = (\n")
        for idx, name in enumerate(names):
            out.write("  " + _QUOTE + name + _QUOTE + ": " + str(idx + 1) + ",\n")
        out.write(")\n")

    elapsed = time.time() - t0
    print("diagrams: compiled " + str(len(tex_files)) + " diagrams into all.pdf in " + f"{elapsed:.2f}s")
    export_svgs(all_pdf, names, svg_dir, force=force_svg)


if __name__ == "__main__":
    main()
