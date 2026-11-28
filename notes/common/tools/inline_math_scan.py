#!/usr/bin/env python3
"""Find inline math in one Part that should be a display equation.

Two signals, both set out in `MATH-LAYOUT.md`:

  bigop  inline math containing a big operator (sum, prod, integral, big
         union/intersection, lim, sup, inf, plus.big, times.big, coprod).
         These almost always belong on a display line of their own.
  long   inline math of at least LONG characters with no big operator. Some of
         these are fine, but each has to be judged: a chain of two or more
         relations or a set-builder with a quantified guard belongs in a
         display.

Skips: display equations, code blocks, raw spans, and comment lines.

Usage:  python3 notes/common/tools/inline_math_scan.py notes/parts/06-real-analysis/
"""
import json
import re
import sys
from pathlib import Path

# A big operator only counts when it is a bare math command such as sum_ or
# integral_. A lim that is quoted as an identifier, `op("lim")` or `"lim"`, names
# an operator in its own right (a category-theoretic limit) and is not a display
# candidate.
# \b does not fire between a letter and "_" (underscore is a word character), so
# "sum_i" and "prod_(k)" must be matched without a trailing boundary. The
# lookbehind keeps "op(\"lim\")" and bare identifiers such as "supremum" out.
BIGOP = re.compile(
    r"(?<![A-Za-z0-9_\"])(sum|prod|integral|union\.big|inter\.big|limsup|liminf|"
    r"plus\.big|times\.big|coprod)(?![A-Za-z0-9])"
    r"|op\(\"lim\"\)|op\(\"sup\"\)|op\(\"inf\"\)"
)
CHAIN = re.compile(r"[=<>]|<=|>=|arrow|equiv|subset")
LONG = 55
DOLLAR = chr(36)
# Typst decides inline vs block math by the SPACES next to the delimiters:
# "$x$" is inline math, "$ x $" is a block (display) equation even when it sits
# in the middle of a sentence. Both forms occur on one source line in this book,
# so the delimiters must be anchored: no whitespace may follow the opening "$"
# or precede the closing "$".
INLINE = re.compile(r"(?<![\$\\])\$(\S[^\$\n]*?\S|\S)\$(?!\$)")


def scan(root):
    hits = []
    for path in sorted(Path(root).rglob('*.typ')):
        in_display = False
        in_fence = False
        for lineno, line in enumerate(path.read_text(encoding='utf-8').splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith('```'):
                in_fence = not in_fence
                continue
            if in_fence or stripped.startswith('//'):
                continue
            if stripped == DOLLAR:
                in_display = not in_display
                continue
            if in_display:
                continue
            for match in INLINE.finditer(line):
                body = match.group(1)
                bigop = bool(BIGOP.search(body))
                if not bigop and len(body) < LONG:
                    continue
                hits.append({
                    'file': str(path),
                    'line': lineno,
                    'length': len(body),
                    'bigop': bigop,
                    'chain': bool(CHAIN.search(body)),
                    'math': body.strip()[:120],
                })
    return hits


if __name__ == '__main__':
    rows = scan(sys.argv[1])
    rows.sort(key=lambda r: (not r['bigop'], -r['length']))
    print(json.dumps({'count': len(rows), 'items': rows}, ensure_ascii=False, indent=1))