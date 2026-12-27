#!/usr/bin/env python3
"""Standalone exact checker of the raw proof. Python 3.10+, standard library.

Run ./expand < layout.mos | python3 reference.py with pipefail enabled.
No floating point, machine word bounds on sums, or shared packing code.
See FORMAT.md for serialization and the paper for the proof rules.
"""
from functools import lru_cache
from itertools import accumulate, product
from operator import mul
from struct import Struct
import sys

read = sys.stdin.buffer.read
word16 = Struct('<H').unpack
supports = [Struct('<' + 'Q' * (k+3)).unpack for k in range(24)]
weights = Struct('<HQ').iter_unpack
D = 2**34
splits = leaves = anchors = 0


def require(test):
    if not test:
        raise ValueError('Invalid proof')


def prune(forms):
    # A tuple lists the positions in a sum, in increasing order.
    def dominates(x, y):
        return len(x) >= len(y) and all(i <= j for i, j in zip(x, y))
    return {y for y in forms if not any(x != y and dominates(x, y) for x in forms)}


@lru_cache(maxsize=16384)
def branches(k, code):
    require(sorted(i % 64 for i in code) == list(range(k)))
    columns, rows = [], []
    for z in code:
        if z < 64:
            g = rows or columns
            require(g and g[-1][0] < z)
            g[-1].append(z)
        elif z < 128:
            require(not rows)
            columns.append([z-64])
        else:
            require(z < 192)
            rows.append([z-128])
    col_leads = [g[0] for g in columns]
    row_leads = [g[0] for g in rows]
    width = prune({tuple(sorted(g)) for g in [col_leads] + rows})
    height = prune({tuple(sorted(row_leads + g)) for g in columns or [[]]})

    def forms(f, last):
        for indices in sorted(f, key=lambda t: sum(2**i for i in t)):
            yield tuple(int(i in indices) for i in range(k)) + (last,)

    def comparisons(f, x):
        return [tuple(D*(a-b) for a, b in zip(x, y)) for y in f if x != y]

    w, v = list(forms(width, 0)), list(forms(height, 1))
    if max(map(len, width)) < 4:
        w.insert(0, (0,)*k + (4,))
    return [((k, a, b), comparisons(w, a) + comparisons(v, b))
            for a, b in product(w, v)]


def support(claim):
    global anchors
    k, w, v = claim
    A, B, *u = supports[k](read(8*(k+3)))
    require(A and B)
    z = sum(map(mul, u, u))
    require(1001*(70*z+17*u[-1]**2) <= 4*A*B*87000)
    anchors += 1
    return tuple(A*a + B*b - c for a, b, c in zip(w, v, u))


def contradiction(rows):
    n = read(1)[0]
    require(1 <= n <= 24)
    total = [0]*24
    data = read(10*n)
    require(len(data) == 10*n)
    for index, m in weights(data):
        require(m > 0)
        for i, coefficient in enumerate(rows[index]):
            total[i] += m * coefficient
    require(max(accumulate(total)) <= 0)


def node(rows, claims):
    global splits, leaves
    k = read(1)[0]
    if k == 0:
        contradiction(rows)
        leaves += 1
        return
    require(k <= 23)
    splits += 1
    if splits % 500000 == 0:
        print(splits, 'splits', leaves, 'leaves', file=sys.stderr, flush=True)
    code = read(k)
    require(len(code) == k)
    for claim, comparisons in branches(k, code):
        old = len(rows)
        claims.append(claim)
        rows.append(support(claim))
        rows.extend(comparisons)
        extra, = word16(read(2))
        require(extra <= 256)
        for _ in range(extra):
            j, = word16(read(2))
            rows.append(support(claims[j]))
        node(rows, claims)
        del rows[old:]
        claims.pop()


if __name__ == '__main__':
    for root in [
        [[1, 0, -1, -1]],
        [[-1, 0, 1, 1], [-1, 1, 1, -1, 1, 1, 1]]
    ]:
        node([tuple(D*x for x in row) for row in root], [])
        print('Completed root, cumulative splits', splits, file=sys.stderr, flush=True)
    require(read(1) == b'')
    print('ACCEPTED', splits, 'splits', leaves, 'leaves', anchors, 'supporting rows')
