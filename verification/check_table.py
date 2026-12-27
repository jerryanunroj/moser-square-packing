#!/usr/bin/env python3
"""Optional cross-check of the hand counts in Section 7, using integers only.

Read Table 3 directly from the LaTeX source. Test all widths allowed by
(22), independently of the geometric estimates for the number of medium
squares. The proof in the paper does not require this script.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

SOURCE = Path(__file__).resolve().parents[1] / "moser-square-packing.tex"
INFEASIBLE = 10**6  # exceeds the height of all 23 squares stacked separately


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def rows(large, medium, small, width):
    """Minimum height over all partitions into rows of the given width.

    The row with a largest square may be placed first. Enumerate its
    contents and recurse on the remaining counts. There is at most one
    large square. All members of each size class are interchangeable.
    """
    if large + medium + small == 0:
        return 0
    height = 23 if large else (17 if medium else 16)
    if width < height:
        return INFEASIBLE
    best = INFEASIBLE
    for m in range(int(not large and medium > 0), medium + 1):
        room = width - 23*large - 17*m
        for s in range(int(large + m == 0), min(small, room // 16) + 1):
            best = min(best, height + rows(0, medium-m, small-s, width))
    return best


def fits(width, height, k, medium):
    """Distribute the three size classes between the two shelf directions."""
    small = k - 1 - medium
    for a, b, c in product(range(2), range(medium+1), range(small+1)):
        h = rows(a, b, c, width)
        # A minimum-height row packing maximizes the available column height.
        if h <= height and rows(1-a, medium-b, small-c, height-h) <= width:
            return True
    return False


def numbers(s):
    return list(map(int, re.findall(r"\d+", s)))


def read_table(source):
    data = source.read_text(encoding="utf-8").split(r"\label{tab:medium}", 1)[1]
    data = data.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    table = {}
    for line in data.strip().splitlines():
        k, mn, pq, f, rt, upper = line.split("&")
        coords = numbers(rt)
        for r, t, cap in zip(coords[::2], coords[1::2], numbers(upper), strict=True):
            key = (int(k), *numbers(mn), *numbers(pq), int(f), r)
            require(key not in table, f"duplicate row {key}")
            table[key] = (t, cap)
    return table


def audit(source):
    table = read_table(source)
    seen = set()
    widths = 0
    for k in range(1, 23):
        budget = 318*k + 882
        # Width at least 64, height at least 23, and W(H+16) <= budget.
        for width in range(64, budget // 39 + 1):
            hmax = budget // width - 16
            widths += 1
            require(not fits(width, hmax, k, min(k-1, 7)),
                    f"possible shorter plan at k={k}, W={width}, H={hmax}")
            m, r = divmod(width, 16)
            # Check each admissible height, keeping the largest t in each
            # class. This uses only the capacity bound f >= 0 in Section 7.1.
            cases = {}
            for h in range(23, hmax+1):
                n, t = divmod(h, 16)
                p, q = 1 + (r < 7), 1 + (t < 7)
                f = m*n + 1 - p*q - k
                if f >= 0:
                    cases[k, m, n, p, q, f, r] = (h, t)
            for key, (height, t) in cases.items():
                require(key in table, f"missing case {key}")
                expected_t, bound = table[key]
                require(expected_t == t, f"height mismatch {key}")
                maximum = max((j for j in range(k) if fits(width, height, k, j)), default=-1)
                require(maximum <= bound < 7, f"medium-square bound failed at {key}")
                print(f"k={k:2}  W={width:2}  H={height:3}  maximum {maximum}  bound {bound}")
                seen.add(key)
    require(seen == set(table), "extra entries in Table 3")
    require(fits(65, 100, 21, 6), "illustration in Section 7.2")
    require(fits(67, 105, 23, 7), "plan with k=23")
    print(f"Checked {widths} widths across k from 1 to 22 and all {len(seen)} cases in Table 3.")


if __name__ == "__main__":
    audit(SOURCE)
