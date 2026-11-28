#!/usr/bin/env python3
"""Report math-heavy PDF lines near or beyond the text area.

`overflow` reports text-area crossings beyond normal side bearings;
`clipped` is the subset whose recorded text extends off the physical page.
`wide_display` reports lines that fit but approach the full text measure.
These are geometric candidates, not a way to distinguish displays from
math-heavy prose, figures or intentionally hanging punctuation.

Usage: python3 notes/common/tools/layout_audit.py build/math-notes-mobile.pdf
"""
import json
import sys

import fitz

SLACK = 2.5  # glyph side bearings can extend slightly beyond the text area
PAGE_SLACK = 0.75
WIDE_RATIO = 0.90
MATH_SHARE = 0.80
POINTS_PER_MM = 72 / 25.4


# Page geometry of each edition, keyed by (width_mm, height_mm, side_margin_mm).
# The phone and iPad pages are both 158mm wide but take 4mm and 6mm side margins,
# so the width alone does not identify the measure; the height does, and the
# tolerance below absorbs the rounding of a PDF's MediaBox.
EDITIONS = (
    (210.0, 297.0, 25.0),    # print: A4, 2.5cm
    (158.0, 227.0, 6.0),     # iPad 10.9": 158x227, 1640:2360
    (148.0, 210.0, 5.0),    # A5 override
    (158.0, 293.5, 4.0),     # phone: 158 x 158*730/393 (island-safe), tight margins
    (65.0, 120.0, 2.5),      # legacy 65mm phone page, if an old PDF is checked
)


def body_bounds(page):
    """Return the left and right edges of the body area, in points."""
    width = page.rect.width / POINTS_PER_MM
    height = page.rect.height / POINTS_PER_MM
    for edition_width, edition_height, margin in EDITIONS:
        if abs(width - edition_width) < 0.1 and abs(height - edition_height) < 0.1:
            inset = margin * POINTS_PER_MM
            return inset, page.rect.width - inset
    raise ValueError(f"Unsupported page size: {width:.1f} × {height:.1f} mm")


def math_lines(page):
    # The default extractor clips at the page boundary, hiding missing glyphs.
    blocks = page.get_text("dict", clip=fitz.INFINITE_RECT())["blocks"]
    for block in blocks:
        if block["type"] != 0:
            continue
        for line in block["lines"]:
            spans = [span for span in line["spans"] if span["text"].strip()]
            area = math_area = 0.0
            for span in spans:
                left, top, right, bottom = span["bbox"]
                size = (right - left) * (bottom - top)
                area += size
                if "Math" in span["font"]:
                    math_area += size
            if not area or math_area < MATH_SHARE * area:
                continue
            x0 = min(span["bbox"][0] for span in spans)
            x1 = max(span["bbox"][2] for span in spans)
            label = "".join(span["text"] for span in spans).strip()
            yield x0, x1, label


def audit(path):
    overflow, clipped, wide = [], [], []
    measures = set()
    with fitz.open(path) as doc:
        page_count = doc.page_count
        for page in doc:
            left, right = body_bounds(page)
            measure = right - left
            measures.add(round(measure, 1))
            for x0, x1, label in math_lines(page):
                width = x1 - x0
                item = [page.number + 1, round(x0, 1), round(x1, 1), round(width), label[:110]]
                if x0 < left - SLACK or x1 > right + SLACK:
                    overflow.append(item)
                    if x0 < -PAGE_SLACK or x1 > page.rect.width + PAGE_SLACK:
                        clipped.append(item)
                elif width > WIDE_RATIO * measure:
                    wide.append(item)
    return {
        "file": path,
        "pages": page_count,
        "measure_pt": next(iter(measures)) if len(measures) == 1 else sorted(measures),
        "overflow": overflow,
        "clipped": clipped,
        "wide_display": wide,
    }


if __name__ == '__main__':
    print(json.dumps(audit(sys.argv[1]), ensure_ascii=False, indent=1))
