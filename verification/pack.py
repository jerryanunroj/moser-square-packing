#!/usr/bin/env python3
"""Construct and check one packing. Uses only the Python standard library.

The inputs are positive rational sides (including finite decimals). The
tokens sqrt3, 1/sqrt3 and q*sqrt3 are also allowed, with q rational.
Output coordinates are lower left corners in input order.
"""
import argparse
import bisect
import contextlib
import json
import lzma
import mmap
import shutil
import tempfile
from fractions import Fraction as F
from functools import total_ordering
from pathlib import Path


@total_ordering
class Q3:
    """Exact a + b sqrt(3). Comparing two elements uses rational squares."""

    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    def __bool__(self):
        return bool(self.a or self.b)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Q3) else Q3(x)

    def __add__(self, other):
        y = self.lift(other)
        return Q3(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        y = self.lift(other)
        return Q3(self.a * y.a + 3 * self.b * y.b, self.a * y.b + self.b * y.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = self.lift(other)
        norm = y.a * y.a - 3 * y.b * y.b
        return self * Q3(y.a / norm, -y.b / norm)

    def __rtruediv__(self, other):
        return self.lift(other) / self

    def __eq__(self, other):
        if not isinstance(other, (Q3, F, int)):
            return NotImplemented
        y = self.lift(other)
        return self.a == y.a and self.b == y.b

    def __lt__(self, other):
        d = self - other
        if d.b == 0:
            return d.a < 0
        if d.b > 0:
            return d.a < 0 and d.a * d.a > 3 * d.b * d.b
        return d.a <= 0 or d.a * d.a < 3 * d.b * d.b

    def __str__(self):
        if not self.b:
            return str(self.a)
        term = ("" if abs(self.b) == 1 else str(abs(self.b)) + "*") + "sqrt3"
        if not self.a:
            return ("-" if self.b < 0 else "") + term
        return str(self.a) + ("-" if self.b < 0 else "+") + term


def side(x):
    if isinstance(x, Q3):
        return x
    s = str(x)
    if s == "sqrt3":
        return Q3(0, 1)
    if s.endswith("/sqrt3"):
        return Q3(0, F(s[:-6]) / 3)
    if s.endswith("*sqrt3"):
        return Q3(0, F(s[:-6]))
    return F(s)


HEADER = b"SHELF2\n"


@contextlib.contextmanager
def layouts(path):
    """Open once for a batch. A compressed file is streamed to temporary storage."""
    path = Path(path)
    with contextlib.ExitStack() as stack:
        if path.suffix == ".xz":
            disk = stack.enter_context(tempfile.TemporaryFile())
            with lzma.open(path, "rb") as src:
                shutil.copyfileobj(src, disk, 2**20)
            disk.flush()
        else:
            disk = stack.enter_context(path.open("rb"))
        data = stack.enter_context(mmap.mmap(disk.fileno(), 0, access=mmap.ACCESS_READ))
        if data[:len(HEADER)] != HEADER:
            raise ValueError("wrong layout format")
        yield data


def record(data, i):
    length = 0
    for j in range(9):
        z = data[i]
        i += 1
        length |= (z & 127) << (7 * j)
        if z < 128:
            if i + length > len(data):
                raise ValueError("truncated layout record")
            return i, i + length
    raise ValueError("malformed length")


def dominates(x, y):
    while y:
        if not x or x & -x > y & -y:
            return False
        x &= x - 1
        y &= y - 1
    return True


def prune(masks):
    out = []
    for x in masks:
        if not any(dominates(u, x) for u in out):
            out = [u for u in out if not dominates(x, u)] + [x]
    return out


def decode(code):
    if sorted(t % 64 for t in code) != list(range(len(code))):
        raise ValueError("plan is not a partition")
    columns, rows = [], []
    for t in code:
        if t < 64:
            bands = rows or columns
            if not bands or bands[-1][0] >= t:
                raise ValueError("invalid shelf leader")
            bands[-1].append(t)
        elif t < 128 and not rows:
            columns.append([t-64])
        elif 128 <= t < 192:
            rows.append([t-128])
        else:
            raise ValueError("invalid group marker")
    return columns, rows


def mask(group):
    return sum(1 << i for i in group)


def shapes(columns, rows):
    across = [mask(j) for j in rows] + [mask(g[0] for g in columns)]
    row_heads = mask(g[0] for g in rows)
    high = [row_heads | mask(j) for j in columns or [[]]]
    ws = prune(across)
    if all(m.bit_count() < 4 for m in ws):
        ws.append(0)  # special width 4x
    return sorted(ws), sorted(prune(high))


def dimension(s, k, forms):
    choices = []
    for m in forms:
        coeff = [int(m >> i & 1) for i in range(k)] + [0 if m else 4]
        value = sum(s[i]*v for i, v in enumerate(coeff) if v)
        choices.append((value, coeff))
    winner = max(choices)  # ties go to the lexicographically largest coefficient list
    return winner[0], choices.index(winner)


def find_layout(s, root, tree):
    i = len(HEADER)
    if root:
        _, i = record(tree, i)
    Q = [0]
    for t in s[:24]:
        Q.append(Q[-1] + t*t)
    for depth in range(160):
        start, stop = record(tree, i)
        if start == stop:
            raise ArithmeticError("a proof leaf cannot contain an uncovered input")
        k = tree[start]
        if not 1 <= k <= 23:
            raise ValueError("invalid prefix")
        i = start+1+k
        bands = decode(tree[start+1:i])
        ws, hs = shapes(*bands)
        W, wi = dimension(s, k, ws)
        H, hi = dimension(s, k, hs)
        x = s[k]
        if 70070*W*(H+x) <= 87000*Q[k] + 70000*x*x:
            return k, W, H, bands, depth+1
        for _ in range(wi*len(hs)+hi):
            _, i = record(tree, i)
        if i >= stop:
            raise ValueError("missing child")
    raise ArithmeticError("excessive depth")


def place(s, columns, rows):
    pos = {}
    w = cut = 0
    for g in columns:
        y = 0
        for i in g:
            pos[i] = (w, y)
            y += s[i]
        w += s[g[0]]
        cut = max(cut, y)
    h = cut
    for g in rows:
        x = 0
        for i in g:
            pos[i] = (x, h)
            x += s[i]
        w = max(w, x)
        h += s[g[0]]
    return w, h, pos, cut


def shelves(s, n, pos, first, w, dx, dy, cap=None):
    x = y = row = 0
    j = first
    while j < n:
        t = s[j]
        if t > w:
            break
        if x + t > w:
            x, y, row = 0, y + row, 0
        if cap is not None and y + t > cap:
            break
        if not x:
            row = t
        pos[j] = (dx + x, dy + y)
        x += t
        j += 1
    return j, y + row


def columns(s, n, gap, which=None):
    """Keep b on the left so it becomes the bottom band after transposition."""
    a, b, c, d = s[:4]
    if which == "A" or (which is None and (a+b)*(a+d) <= (a+b+c)*(c+d)):
        tag = "A"
        w, h, top = a+b, a+d, b+c
        pos = {0: (b, 0), 1: (0, 0), 2: (0, b), 3: (b, a)}
    else:
        tag = "B"
        w, h, top = a+b+c, c+d, b
        pos = {0: (b, 0), 1: (0, 0), 2: (a+b, 0), 3: (a+b, c)}
    j, _ = shelves(s, n, pos, 4, b, 0, top, gap)
    axis = "vertical"
    if j < n:
        w, h = h, w
        axis = "horizontal"
        pos = {i: (v, u) for i, (u, v) in pos.items()}
        end, add = shelves(s, n, pos, j, w, 0, h)
        if end != n:
            raise ArithmeticError("column extension failed")
        h += add
    return w, h, pos, {"columns": tag, "in_gap": j-4, "cut": b, "axis": axis}


def from_plan(s, n, root, tree):
    k, W, H, bands, depth = find_layout(s, root, tree)
    w, h, pos, cut = place(s, *bands)
    if w > W or h != H:
        raise ArithmeticError("dimension mismatch")
    best = None
    for width in [W, F(1007, 1000)*W]:
        out = pos.copy()
        end, added = shelves(s, n, out, k, width, 0, H)
        if end < n:
            raise ArithmeticError("shelf extension failed")
        height = H + added
        if best is None or width*height < best[0]*best[1]:
            best = width, height, out
    return (*best, {"root": root, "prefix": k, "tested": depth, "cut": cut,
                    "axis": "horizontal", "widened": best[0] > W})


def check_cut(sides, positions, axis, cut):
    """After any transposition check columns below the cut and rows above it."""
    bands = [[], []]
    for t, (x, y) in zip(sides, positions):
        if axis == "vertical":
            x, y = y, x
        if y+t <= cut:
            bands[0].append((x, t))
        elif y >= cut:
            bands[1].append((y, t))
        else:
            raise ArithmeticError("a square crosses the cut")
    for band in bands:
        edge, last = 0, None
        for p, t in sorted(band):
            if p != last and p < edge:
                raise ArithmeticError("overlapping shelves")
            last, edge = p, max(edge, p+t)


def check(sides, width, height, positions):
    """Check rectangular containment, separation and the sharp area inequality."""
    if len(positions) != len(sides) or not sides:
        raise ValueError("a position is required for every square")
    # A sweep with two Fenwick trees counts active intervals starting
    # before the new top, less those ending at or below the new bottom.
    # At a tied x coordinate, removals precede insertions.
    levels = []
    for t, (x, y) in zip(sides, positions):
        if t <= 0 or x < 0 or y < 0 or x+t > width or y+t > height:
            raise ArithmeticError("outside the rectangle")
        levels.extend([y, y+t])
    levels.sort()
    events = []
    for t, (x, y) in zip(sides, positions):
        lo = bisect.bisect_left(levels, y)+1
        hi = bisect.bisect_left(levels, y+t)+1
        events.extend([(x, 1, lo, hi), (x+t, -1, lo, hi)])

    def add(tree, i, delta):
        while i < len(tree):
            tree[i] += delta
            i += i & -i

    def count(tree, i):
        result = 0
        while i:
            result += tree[i]
            i &= i - 1
        return result

    starts = [0]*(len(levels)+1)
    ends = [0]*(len(levels)+1)
    for _, delta, lo, hi in sorted(events):
        if delta > 0 and count(starts, hi-1) != count(ends, lo):
            raise ArithmeticError("interior overlap")
        add(starts, lo, delta)
        add(ends, hi, delta)
    S = sum(t*t for t in sides)
    excess = 3*width*height - 2*S
    if excess > 0 and excess*excess > 3*S*S:
        raise ArithmeticError("area bound failed")
    return S


class NeedTree(ValueError):
    """A non-analytic input needs the decision tree."""


def select(items, k):
    """Zero-based kth smallest of distinct keys, by median of medians."""
    while len(items) > 40:
        medians = [sorted(items[i:i+5])[2] for i in range(0, len(items)-4, 5)]
        pivot = select(medians, len(medians)//2)
        low, high = [], []
        for key in items:
            if key < pivot:
                low.append(key)
            elif key > pivot:
                high.append(key)
        if k < len(low):
            items = low
        elif k > len(low):
            k -= len(low)+1
            items = high
        else:
            return pivot
    return sorted(items)[k]


def partition(items, k):
    """The k largest and the remaining items. Neither part needs sorting."""
    pivot = select(items, len(items)-k)
    hi, lo = [], []
    for key in items:
        (lo if key < pivot else hi).append(key)
    if len(hi) != k:
        raise ArithmeticError("partition failed")
    return hi, lo


def by_rank(sides):
    """Keep the first 24 and round the rest upwards in relative rank groups.

    The sort key (side, -input position) is unique even at ties. Inside a
    group, every slot has the maximum side for that group. No integer
    conversions, logarithms or rounding of the real side lengths are used.
    """
    items = [(v, -i) for i, v in enumerate(sides)]
    top, tail = partition(items, 24) if len(items) > 24 else (items, [])
    top.sort(reverse=True)
    order = [-i for _, i in top]
    upper = [v for v, _ in top]
    blocks = 0

    def group(values, left):
        nonlocal blocks
        m = len(values)
        right = left+m-1
        if 2175*right <= 2177*left:
            blocks += 1
            length = max(values)[0]
            order.extend(-i for _, i in values)
            upper.extend([length]*m)
        elif m <= 32:
            # Sorting only bounded-size leaves gives the same rank bound.
            blocks += m
            for v, i in sorted(values, reverse=True):
                order.append(-i)
                upper.append(v)
        else:
            big, small = partition(values, m//2)
            group(big, left)
            group(small, left+len(big))

    if tail:
        group(tail, 25)
    if any(t < sides[j] for t, j in zip(upper, order)):
        raise ArithmeticError("group side too small")
    if any(u < v for u, v in zip(upper, upper[1:])):
        raise ArithmeticError("groups out of order")
    return order, upper, blocks


def solve(values, tree=None, linear=False):
    sides = [side(v) for v in values]
    if not sides or min(sides) <= 0:
        raise ValueError("enter a nonempty list of positive sides")
    n = len(sides)
    if linear:
        order, s, groups = by_rank(sides)
    else:
        order = sorted(range(n), key=sides.__getitem__, reverse=True)
        s = [sides[i] for i in order]
    s.extend([F(0)] * max(0, 24-n))
    a, b, c, d, x, y, z = s[:7]
    gap = a+d-b-c
    four = min((a+b)*(a+d), (a+b+c)*(c+d))
    Q = a*a+b*b+c*c+d*d
    S = sum(t*t for t in sides)
    Sr = sum(t*t for t in s)
    local = 70*four >= 87*Q + 3*(S-Q)
    if local or (c+d >= a and gap >= x+y+z):
        w, h, pos, meta = columns(s, n, gap)
    else:
        root = 0 if c+d <= a else 1
        if tree is None:
            raise NeedTree("this input needs the layout file")
        w, h, pos, meta = from_plan(s, n, root, tree)
    xy = [None] * n
    for i, j in enumerate(order):
        xy[j] = pos[i]
    check(sides, w, h, xy)
    check_cut(sides, xy, meta["axis"], meta["cut"])
    meta["cut"] = str(meta["cut"])
    if linear:
        if Sr < S or 2175*Sr > 2177*S:
            raise ArithmeticError("rank bound failed")
        meta.update(tail_groups=groups, rounded_area=str(Sr))
    if w*h < max(S, four) or 70*w*h > max(87*Sr, 70*four):
        raise ArithmeticError("four-square estimate failed")
    if 250*w*h > max(311*S, 250*four):
        raise ArithmeticError("grouped estimate failed")
    if "root" in meta and 70*w*h > 87*Sr:
        raise ArithmeticError("outside-region estimate failed")
    if "columns" in meta and 5*(w*h-four) > 6*(Sr-Q):
        raise ArithmeticError("gap estimate failed")
    dimensions = None
    if local:
        dimensions = []
        for label, u, v in [("A", a+b, a+d), ("B", a+b+c, c+d)]:
            w0, h0, points, info = columns(s, n, gap, label)
            if (w0, h0) != (u, v):
                raise ArithmeticError("local shape mismatch")
            check_cut(s[:n], [points[i] for i in range(n)], info["axis"], info["cut"])
            if u*v == four:
                check(s[:n], u, v, [points[i] for i in range(n)])
                dimensions.append([str(u), str(v)])
        if not dimensions or w*h != four:
            raise ArithmeticError("local optimality failed")
    return {"width": str(w), "height": str(h), "area": str(w*h),
            "total_square_area": str(S), "ratio": str(w*h/S),
            "four_square_lower_bound": str(four),
            "certified_optimal": w*h == max(S, four),
            "all_optimal_dimensions": dimensions,
            "method": meta, "squares": [
                {"side": str(t), "x": str(u), "y": str(v)}
                for t, (u, v) in zip(sides, xy)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides", nargs="*")
    parser.add_argument("--file", type=Path, help="read additional whitespace-separated sides")
    parser.add_argument("--tree", type=Path, default=Path(__file__).with_name("layout.mos.xz"))
    parser.add_argument("--linear", action="store_true",
                        help="construct in linear arithmetic time by grouping the tail by rank")
    args = parser.parse_args()
    values = args.sides + (args.file.read_text().split() if args.file else [])
    try:
        answer = solve(values, linear=args.linear)
    except NeedTree:
        with layouts(args.tree) as tree:
            answer = solve(values, tree, linear=args.linear)
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
