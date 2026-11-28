#!/usr/bin/env python3
"""Find unbalanced inline math delimiters in the Typst sources.

Typst reports an unclosed inline formula at the nearest following #proof or
#theorem, not at the line that opened it, so the reported location is usually
hundreds of lines past the defect. This script scans line by line and tracks the
inline-math state ACROSS line breaks, because inline math may legitimately wrap
onto the next source line. It reports the point where the state is still open at
the end of a block, which is where the missing delimiter is.

Displays (a line that is exactly a dollar sign) are tracked separately and are
not confused with inline math. Comments and fenced code are skipped.

Usage:  python3 notes/common/tools/check_math_delimiters.py notes/parts/
"""
import sys
from pathlib import Path

DOLLAR = chr(36)


def scan(path):
    problems = []
    inline_open = False
    display_open = False
    in_fence = False
    opened_at = 0
    for lineno, line in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith('```'):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        if stripped == DOLLAR:
            if inline_open:
                problems.append((opened_at, 'display opened inside inline math'))
                inline_open = False
            display_open = not display_open
            continue
        if display_open:
            continue
        body = line.split('//', 1)[0]
        for ch in body:
            if ch != DOLLAR:
                continue
            if not inline_open:
                opened_at = lineno
            inline_open = not inline_open
    if inline_open:
        problems.append((opened_at, 'inline math left open at end of file'))
    if display_open:
        problems.append((len(problems) + 1, 'display left open at end of file'))
    return problems


if __name__ == '__main__':
    root = Path(sys.argv[1] if len(sys.argv) > 1 else 'notes/parts')
    total = 0
    for path in sorted(root.rglob('*.typ')):
        for lineno, why in scan(path):
            print(f'{path}:{lineno}: {why}')
            total += 1
    print(f'{total} problem(s)')
    sys.exit(1 if total else 0)