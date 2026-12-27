#!/usr/bin/env python3
"""Deterministic regression tests for the coordinate constructor.

The proof of universal coverage is a separate computation. These tests
exercise the packing implementation, including ties, padding, large tails,
irrational sides in Q(sqrt(3)) and the sharp example.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import random
from pack import Q3, side, layouts, solve, check


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def cases(seed, n, size):
    rng = random.Random(seed)
    yield ["sqrt3", 1, 1, 1]
    yield [1, "1/sqrt3", "1/sqrt3", "1/sqrt3"]
    yield ["3/2*sqrt3", "1.5", "1.5", "1.5", "0.000001"]
    yield [50, 36, 36, 24, 13]
    yield [23] + [17]*7 + [16]*15
    yield [1000000, 577351, 577351, 577351, 1]
    yield [1000000, 577349, 577349, 577349, 1]
    yield [1000, 641, 510, 500, 330, 290, 200, 150, 120, 110, 90, 57]
    yield [100, 60, 60, 60, 20, 12, 8]  # G = x+y+z
    yield [100, 60, 60, 40, 20, 20]   # equality c + d = a
    yield [100, 60, 60, 60, 10, 10]
    yield [100, 60, 60, 60, 25, 8] 
    yield [100, 60, 60, 60, 10] + [10]*60
    yield [100, 52, 52, 52, 18] + [9]*150
    yield [100, 58, 58, 58] + [F(1, 1000)]*100
    yield [1, F(1, 6), F(1, 6), F(1, 7)]
    yield [1, F(1, 4), F(1, 4), F(1, 6)]
    yield [1] + [F(1, 10**j) for j in range(1, 100)]
    yield [1] * 1000
    yield [F(1, j) for j in range(1, 1001)]
    yield [F(1, 2*j+1) for j in range(1000)]
    for k in range(1, size+1):
        yield from combinations_with_replacement(range(1, 6), k)
    for i in range(n):
        k = rng.choice([rng.randint(1, 12), rng.randint(13, 65), rng.randint(1, 135)])
        if i % 9 == 0:
            vals = [1000, 580, 579, 578, rng.randint(1, 400)]
            vals += [rng.randint(1, 220) for _ in range(k % 19)]
        elif i % 9 == 1:
            vals = rng.choices(range(1, 11), k=k)
        elif i % 9 == 2:
            vals = [rng.randint(3500, 6000) for _ in range(k)] + [10000]
        elif i % 9 == 3:
            vals = [F(rng.randint(1, 47), 1+rng.randint(0, 13)) for _ in range(k)]
        elif i % 9 == 4:
            vals = [100000]+[rng.randint(1, 47500) for _ in range(k)]
        elif i % 9 == 5:
            vals = [rng.randint(1, 10000) for _ in range(k)]
        elif i % 9 == 6:
            vals = [1]*rng.randint(1, 8)+[F(1, rng.randint(2, 16)) for _ in range(k)]
        elif i % 9 == 7:
            vals = [rng.randint(92, 100) for _ in range(k)]
        else:
            vals = [Q3(rng.randint(1, 19), rng.randint(0, 7)) for _ in range(1+k%10)]
        rng.shuffle(vals)
        yield vals


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--tree", type=Path, default=Path(__file__).with_name("layout.mos.xz"))
    arg.add_argument("--random", type=int, default=500)
    arg.add_argument("--size", type=int, default=7)
    arg.add_argument("--seed", type=int, default=381025)
    args = arg.parse_args()
    for a, b in [(side("sqrt3"), Q3(0, 1)), (side("1/sqrt3"), Q3(0, F(1, 3))),
                 (side("1/4*sqrt3"), Q3(0, F(1, 4))), (side("0.01"), F(1, 100))]:
        require(a == b, "parser")
    for w, h, pos in [(1, 1, [(0, 0), (0, 0)]), (2, 1, [(0, 0), (2, 0)]),
                      (3, 1, [(0, 0), (1, 0)])]:
        try:
            check([1, 1], w, h, pos)
        except ArithmeticError:
            pass
        else:
            raise AssertionError("invalid packing accepted")
    count, depth, largest = Counter(), 0, 0
    with layouts(args.tree) as tree:
        for i, values in enumerate(cases(args.seed, args.random, args.size)):
            try:
                p = solve(values, tree)
            except Exception:
                print("Failing case", i, list(map(str, values)))
                raise
            m = p["method"]
            largest = max(largest, m.get("prefix", 0))
            depth = max(depth, m.get("tested", 0))
            if i in (0, 1):
                require(p["ratio"] == "2/3+1/3*sqrt3" and p["certified_optimal"], "sharp ratio")
                require(len(p["all_optimal_dimensions"]) == 2, "both sharp dimensions")
            if i == 2:
                require(p["certified_optimal"], "four-square dominance")
            if i == 3:
                require(int(p["area"]) == 6364 and p["certified_optimal"], "worked example")
            if i == 4:
                require(m.get("prefix") == 23, "deep prefix")
            if i in (5, 6):
                require(len(p["all_optimal_dimensions"]) == 1 and p["certified_optimal"],
                        "unique optimal shape")
                require(m["columns"] == ("A" if i == 5 else "B"), "correct side of tie")
            if "columns" in m:
                count[("columns", m["columns"], m["in_gap"] < len(values)-4)] += 1
            else:
                count[("tree", m["root"], m["widened"])] += 1
    require({k[1] for k in count if k[0]=="tree"} == {0, 1}, "both trees")
    require({k[1] for k in count if k[0]=="columns"} == {"A", "B"}, "both column layouts")
    print("Passed", sum(count.values()), "cases with seed", args.seed)
    print("Largest selected prefix", largest, "Most plans tested", depth)
    for k, v in sorted(count.items()):
        print(k, v)


if __name__ == "__main__":
    main()
