#!/usr/bin/env python3
"""Match the compact packing tree to the integer certificate, in order.

This structural cross-check skips the numerical witnesses. For the proof
of the inequalities use reference.py, as explained in the verification guide.
"""
import lzma
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from pathlib import Path
from struct import Struct

import pack
import reference

ROOT = Path(__file__).resolve().parent
u16 = Struct("<H")


@dataclass
class Stats:
    tests: int = 0
    leaves: int = 0
    depth: int = 0
    rank: int = 0
    supports: int = 0


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


@lru_cache(maxsize=16384)
def branch_count(code):
    """Compare all width and height forms in the exact order used at a node."""
    k = len(code)
    widths, heights = pack.shapes(*pack.decode(code))
    claims = [c for c, _ in reference.branches(k, code)]

    def coeff(mask, final):
        return tuple((mask >> i) & 1 for i in range(k)) + (final,)

    constructed = [(k, coeff(w, 0 if w else 4), coeff(h, 1))
                   for w, h in product(widths, heights)]
    require(constructed == claims, "branch order disagrees")
    return len(claims)


def compare(raw, tree):
    start, pos = len(pack.HEADER), 0
    path = []

    def read16():
        nonlocal pos
        value, = u16.unpack_from(raw, pos)
        pos += 2
        return value

    def node(index, stats):
        nonlocal pos
        i, end = pack.record(tree, index)
        stats.depth = max(stats.depth, len(path))
        k = raw[pos]
        pos += 1
        if not k:
            require(i == end, "expected a leaf")
            count = raw[pos]
            require(1 <= count <= 24, "invalid leaf size")
            pos += 1 + 10 * count
            stats.leaves += 1
            return end

        require(1 <= k <= 23 and end >= i + 1 + k, "invalid plan")
        code = raw[pos:pos+k]
        require(tree[i] == k and tree[i+1:i+1+k] == code, "different plans")
        pos += k
        i += 1+k
        stats.tests += 1
        stats.rank = max(stats.rank, k+1)
        path.append(k)
        for _ in range(branch_count(code)):
            pos += 8 * (k+3)
            extra = read16()
            require(extra <= 256, "invalid number of extra supports")
            stats.supports += 1 + extra
            for _ in range(extra):
                parent = read16()
                require(parent < len(path), "invalid failure index")
                pos += 8 * (path[parent]+3)
            i = node(i, stats)
        path.pop()
        require(i == end, "subtree length disagrees")
        return end

    for index in (1, 2):
        stats = Stats()
        start = node(start, stats)
        print("Tree", index, stats)
    require(pos == len(raw) and start == len(tree), "trailing or missing data")
    print("MATCHED all plans and branches in both files")


if __name__ == "__main__":
    with pack.layouts(ROOT / "layout.mos.xz") as tree:
        compare(lzma.decompress((ROOT / "Moser-events.xz").read_bytes()), tree)
