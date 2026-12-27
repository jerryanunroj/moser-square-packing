#!/usr/bin/env python3
"""Regression tests for deterministic selection, rounding and large packings."""
import argparse
from pathlib import Path
from random import Random
from fractions import Fraction as F
from pack import Q3, by_rank, layouts, partition, select, solve


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--tree", type=Path, default=Path(__file__).with_name("layout.mos.xz"))
    arg.add_argument("--seed", type=int, default=72013)
    arg.add_argument("--large", type=int, default=100000)
    args = arg.parse_args()
    gen = Random(args.seed)
    for m in range(1, 513):
        keys = [(gen.randrange(1, 21), -i) for i in range(m)]
        if m % 4 < 2:
            keys.sort(reverse=(m % 4 == 0))
        ordered = sorted(keys)
        for k in [0, m//2, m-1, gen.randrange(m)]:
            require(select(keys, k) == ordered[k], "selection")
            if k > 0:
                hi, lo = partition(keys, k)
                require(sorted(hi) == ordered[m-k:] and sorted(lo) == ordered[:m-k], "split")
    print("Selection and partition tests passed for sizes 1 through 512", flush=True)
    for n in [1,4,5,23,24,25,75,76,80,1237,1293,1294,3881,20480,81921,args.large]:
        values = [gen.randrange(1, 2*n+1) for _ in range(n)]
        order, upper, blocks = by_rank(values)
        exact = sorted(values, reverse=True)
        require(sorted(order) == list(range(n)), "permutation")
        require(upper[:24] == exact[:24], "top 24")
        for j, v in enumerate(upper, start=1):
            least = (2175*j + 2176)//2177
            require(exact[j-1] <= v <= exact[least-1], "relative rank interval")
        require(2175*sum(x*x for x in upper) <= 2177*sum(x*x for x in exact),
                "rounded area")
    print("Rank and area bounds passed with seed", args.seed, flush=True)
    with layouts(args.tree) as tree:
        def run(name, values):
            gen.shuffle(values)
            p = solve(values, tree, linear=True)
            m = p["method"]
            m["raised"] = m["rounded_area"] != p["total_square_area"]
            print(name, "sides", len(values), "path", m.get("columns", m.get("root")),
                  "groups", m["tail_groups"], "raised", m["raised"],
                  "area / S", p["ratio"], flush=True)
            require(len(p["squares"]) == len(values), "output length")
            return m
        run("extremal", ["sqrt3",1,1,1])
        run("mixed", [Q3(i%7, 1+i%11) if i%3 else F(1, 10) for i in range(270)])
        run("many ties", [17]*8193)
        run("in gap", [1000000,577350,577350,577350]+[1]*5500)
        run("gap overflow", [10000,6000,6000,6000]+[gen.randrange(1,1001) for _ in range(8192)])
        run("tree 0", [10**7]+[gen.randrange(1,10001) for _ in range(6000)])
        run("tree 1", [10000,6000,6000,6000,3000,2900]+[gen.randrange(1,1100) for _ in range(4500)])
        if args.large >= 100:
            m = run("distinct", list(range(1,args.large+1)))
            if args.large >= 100000:
                require(m["raised"], "did not exercise rounding")
            m = run("large gap extension", [100*args.large]+[60*args.large]*3 +
                    list(range(1,args.large+1)))
            if args.large >= 100000:
                require(m["raised"], "did not exercise rounding")
    print("All grouped packing tests passed.")


if __name__ == "__main__":
    main()
