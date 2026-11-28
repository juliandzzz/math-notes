#!/usr/bin/env python3
"""Find big operators whose subscript swallows the following group.

In Typst math, `sum_k(x)` attaches the parenthesised group to the subscript
instead of leaving it as the summand: the operator renders with the whole
expression as its index and no body. The form is legal, compiles without a
warning, and is visible only in the PDF as a sum whose summand is missing.

The rule is: after a subscripted operator, separate it from a following group
with a space (`sum_k (x)`) or brace the subscript (`sum_(k) (x)`).

Reports every `sum`/`prod`/`integral`/`union.big`/`inter.big`/`lim`/`sup`/`inf`
immediately followed by `_` plus a group starting with `(`.

Usage:  python3 notes/common/tools/check_math_subscripts.py notes/parts/
"""
import re
import sys
from pathlib import Path

PATTERN = re.compile(
    r"(?<![A-Za-z0-9_\"])(sum|prod|integral|union\.big|inter\.big|liminf|limsup|sup|inf)"
    r"_(?:[A-Za-z0-9]+|\{[^}]*\})\("
)


if __name__ == '__main__':
    root = Path(sys.argv[1] if len(sys.argv) > 1 else 'notes/parts')
    total = 0
    for path in sorted(root.rglob('*.typ')):
        for lineno, line in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
            if line.strip().startswith('//'):
                continue
            for match in PATTERN.finditer(line):
                print(f'{path}:{lineno}: {match.group(0)}')
                total += 1
    print(f'{total} suspect subscript(s)')
    sys.exit(1 if total else 0)