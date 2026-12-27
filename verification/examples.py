#!/usr/bin/env python3
"""Reproduce Figure 5 and both columns of areas in Table 1 using rationals.

No part of the finite proof depends on these sample calculations.
The two inputs for Table 1 are supplied in examples/.
"""
from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal

import pack

ROOT = Path(__file__).resolve().parent
R, ETA = F(87, 70), F(1001, 1000)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def decimal(x):
    """Display only. All comparisons are made using exact fractions."""
    return format(Decimal(x.numerator) / Decimal(x.denominator), "f")


def path(s, tree):
    """Follow failed tests in the second tree, using the stated tie rule."""
    a, b, c, d, x, y, z = s[:7]
    require(a < c+d and a+d-b-c < x+y+z, "second tree expected")
    _, pos = pack.record(tree, len(pack.HEADER))
    for step in range(1, 36):
        start, stop = pack.record(tree, pos)
        require(start < stop, "unexpected leaf")
        k = tree[start]
        pos = start+1+k
        cols, rows = pack.decode(tree[start+1:pos])
        widths, heights = pack.shapes(cols, rows)
        W, i = pack.dimension(s, k, widths)
        H, j = pack.dimension(s, k, heights)
        x = s[k]
        passed = ETA*W*(H+x) <= R*sum(u*u for u in s[:k]) + x*x
        yield step, k, cols, rows, W, H, passed
        if passed:
            return
        for _ in range(i*len(heights)+j):
            _, pos = pack.record(tree, pos)
        require(pos < stop, "missing subtree")
    raise ArithmeticError("unexpected depth")


def groups(s, shelves):
    return " ".join("(" + ",".join(str(s[i]) for i in g if s[i]) + ")"
                    for g in shelves if s[g[0]]) or "-"


def five(tree):
    print("Figure 5. A path through the second tree")
    s = list(map(F, (50, 36, 36, 24, 13))) + [F(0)]*19
    areas = []
    for step, k, cols, rows, W, H, passed in path(s, tree):
        print(f"{step}  k={k}  columns {groups(s,cols):15} rows {groups(s,rows):24}"
              f"  {W} x {H} = {W*H}  {'pass' if passed else 'fail'}")
        areas.append(W*H)
    require(areas == [7396, 7300, 7320, 7310, 6364], "unexpected path")
    out = pack.solve(s[:5], tree)
    require(out["certified_optimal"] and out["area"] == "6364", "final packing")


def complete(s, k, width, H):
    height, count, used = H, 0, 0
    for u in s[k:]:
        if used == 0 or used+u > width:
            height += u
            count += 1
            used = 0
        used += u
    return count, width*height


def greater_than_sharp(area, S):
    r = 3*area-2*S
    return r > 0 and r*r > 3*S*S


def widths(tree):
    print("\nTable 1. Completing a common prefix")
    families = [[F(v) for v in (ROOT/"examples"/f"width-{name}.txt").read_text().split()]
                for name in ["a", "b"]]
    require(families[0][:24] == families[1][:24], "prefixes differ")
    expected = [((75, F("74872.50")), (75, F("75396.6075"))),
                ((76, F("75324.75")), (61, F("62280.6339")))]
    for name, s, wanted in zip(["I", "II"], families, expected):
        S = sum(u*u for u in s)
        require(len(s) == 324 and S == F("60522.68"), "size or total area")
        step, k, cols, rows, W, H, passed = list(path(s, tree))[-1]
        require(passed and (step, k, W, H) == (18, 23, 67, 105), "prefix test")
        require(not cols and len(rows) == 6, "unexpected shelves")
        print(f"Family {name}, k={k}, test {step}, S={decimal(S)}")
        print("  rows", groups(s, rows))
        V = F(1007, 1000)*W
        widths_used = [W, V]
        outcomes = tuple(complete(s, k, width, H) for width in widths_used)
        require(outcomes == wanted, "completion differs from Table 1")
        for w, (n, a) in zip(widths_used, outcomes):
            print(f"  width {decimal(w):6}  {n} new rows  area {decimal(a)}")
        lo, hi = sorted(a for _, a in outcomes)
        require(lo <= R*S and greater_than_sharp(hi, S), "wrong area comparison")
        require(F(pack.solve(s, tree)["area"]) == lo, "coordinate check")


if __name__ == "__main__":
    with pack.layouts(ROOT/"layout.mos.xz") as tree:
        five(tree)
        widths(tree)
    print("\nAll example checks passed.")
