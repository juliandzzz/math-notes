#!/usr/bin/env python3
"""Catch the two math defects that compile cleanly and show up only in the PDF.

  1. A display break written with TWO backslashes. Two backslashes escape each
     other: the line does not break and a literal backslash is printed into the
     formula. Every break marker must be a single backslash.
  2. A literal backslash glyph in the rendered PDF. This is the authoritative
     check, because it measures output rather than source: pass a built PDF and
     every printed backslash is reported with its page.

Pass a Part source directory, a built PDF, or both. Exits non-zero when it finds
anything, so it can gate a build.

Usage:
    python3 notes/common/tools/check_math_breaks.py notes/parts/12-discrete-mathematics/
    python3 notes/common/tools/check_math_breaks.py build/math-notes-part12.pdf
"""
import sys
from pathlib import Path

ONE = chr(92)
TWO = ONE + ONE


def scan_sources(root):
    problems = []
    for path in sorted(root.rglob('*.typ')):
        for lineno, line in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
            if line.strip().startswith('//'):
                continue
            body = line.rstrip()
            # Three backslashes is an escaped backslash at the end of a formula,
            # not a break marker; skip it to avoid reporting a false positive.
            if body.endswith(TWO) and not body.endswith(TWO + ONE):
                problems.append(f'{path}:{lineno}: line ends in two backslashes')
    return problems


def scan_pdf(path):
    try:
        import fitz
    except ImportError:
        return [f'{path}: PyMuPDF unavailable, PDF check skipped']
    problems = []
    doc = fitz.open(str(path))
    for pno in range(doc.page_count):
        for block in doc[pno].get_text('dict')['blocks']:
            if block.get('type') != 0:
                continue
            for line in block.get('lines', []):
                text = ''.join(s['text'] for s in line.get('spans', []))
                if ONE not in text:
                    continue
                # A backslash followed by an opening brace is set difference,
                # "$S^n backslash {N}$", a deliberate symbol rather than a break
                # marker. A real break artifact appears before a relation or at
                # the end of the formula. Strip the legitimate ones first.
                residue = text
                for i2, ch in enumerate(text):
                    if ch != ONE:
                        continue
                    rest = text[i2 + 1:].lstrip()
                    if rest.startswith('{'):
                        residue = residue.replace(ONE, '', 1)
                        continue
                if ONE in residue:
                    problems.append(f'{path}: page {pno + 1}: rendered backslash in {text.strip()[:70]!r}')
    return problems


if __name__ == '__main__':
    problems = []
    for arg in sys.argv[1:]:
        target = Path(arg)
        if target.is_dir():
            problems += scan_sources(target)
        elif target.suffix == '.pdf':
            problems += scan_pdf(target)
        else:
            problems.append(f'{target}: not a directory or PDF')
    for problem in problems:
        print(problem)
    print(f'{len(problems)} suspect line(s)')
    sys.exit(1 if problems else 0)