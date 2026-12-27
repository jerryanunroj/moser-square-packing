# How to check the finite proof

Section 5 of the paper gives the mathematics. This specification suffices to implement a separate checker. All ranks and indices **in a file** start at zero. The paper numbers the sides from one. The side vector for the proof is $`s=(s_0,\ldots,s_{23})`$.

## One geometry rule

A plan starts with one byte $`k`$, where $`1\le k\le23`$, followed by exactly $`k`$ token bytes. The low six bits of the tokens must be a permutation of $`0,\ldots,k-1`$.

| Token | Action |
| --- | --- |
| $`64+i`$ | Start a column with square $`i`$. |
| $`128+i`$ | Start a row with square $`i`$. |
| $`i`$ | Add square $`i`$ to the current group. |

There must be a group before any addition. Every added rank must be strictly larger than the rank starting that group. Columns precede rows. A plan may consist entirely of one kind. Codes of 192 or more are invalid.

Let $`x=s_k`$. Represent subsets of the first $`k`$ ranks by bit masks with rank zero in the least significant bit. The value of a mask is the sum of its sides. Make the following two lists of masks.

* For the width, take one mask of all column leaders and one mask for each row.
* For the height, take the union of the row leaders with each column in turn. If there are no columns, take the row leaders alone.

Remove duplicate masks. In each list remove every mask dominated by a different mask in the same list. The increasing index list $`I`$ dominates $`J`$ if $`|I|\ge |J|`$ and $`I_j\le J_j`$ for all entries of $`J`$. On ordered sides this can only increase the corresponding sum. Sort the surviving masks by increasing unsigned integer value.

The width forms $`w`$ are the width sums. Prepend the form $`4x`$ exactly when every surviving width mask has fewer than four members. A width with four or more members already dominates $`4x`$. The vertical forms $`h`$ are the height sums **plus** $`x`$. Keep their mask order.

A split has one child for every pair $`(w,h)`$, with the width loop outside and the vertical loop inside. These pairs are reconstructed by the checker. No child count or chosen maximum is trusted.

## Starting rows and the active path

Take $`D=2^{34}`$. A row is an integer coefficient vector, padded with zeros to length 24. Its intended sign is positive on the side vector, with ties decided by its first nonzero coefficient. The two trees start with the following rows in order. Each row shown is multiplied by $`D`$.

1. The first tree starts with $`(1,0,-1,-1)`$.
2. The second starts with $`(-1,0,1,1)`$, followed by $`(-1,1,1,-1,1,1,1)`$.

On a path keep two ordered lists, the rows and the failed tests. Initially the latter is empty. Each child adds a failure $`(k,w,h)`$. Add its support row first, then comparisons $`D(w-w')`$ for every other width, then $`D(h-h')`$ for every other vertical form, in the orders above. Finally add any extra supports, in stream order. On return from a child restore both lists to the state before entering it.

A support for a failure consists of unsigned integers $`A,B,u_0,\ldots,u_k`$. Require $`A,B\gt 0`$ and

```math
1001\left(70\sum_{i<k}u_i^2 + 87u_k^2\right)\le 87000\cdot 4AB.
```

Append the row $`Aw+Bh-u`$, treating forms as coefficient vectors. In the paper $`A,B`$ in this calculation are denoted by $`P,N`$.

A leaf presents one to 24 pairs of row indices and positive integer multipliers. Add the indicated multiples of the active rows. **All 24 prefix sums of this total must be nonpositive.** The combination is nonempty, even when the resulting vector is zero. This is impossible for positive rows by summation by parts and the tie convention.

## Three encodings

All fixed-width fields are unsigned little-endian integers. `U8`, `U16`, `U32` and `U64` use one, two, four and eight bytes. There is no padding. Each encoding must end exactly after the two complete trees.

### Compact layout

After decompressing `layout.mos.xz` the first seven bytes are the ASCII string `SHELF2` and a line feed. The two roots follow in order. A record starts with its payload length in unsigned base 128, low groups first. Bit 7 indicates a further group. Use the shortest representation, with lengths below $`2^{55}`$. A zero denotes a leaf. A nonzero length counts all bytes of the plan and its child records, including their lengths, excluding the current length. The payload begins with the plan and then contains one record per child in order.

### Raw proof

This is the output of `expand` without flags, the input to `check` and `reference.py`, and the content of the bundled `Moser-events.xz` after decompression. No magic string or length precedes the first root.

```text
forest    = node node
node      = 0:U8 count:U8 (row:U16 multiplier:U64)[count]
          | k:U8 token:U8[k] child[all reconstructed pairs]
child     = support(current failure) extra:U16
            (failure:U16 support(indexed failure))[extra] node
support   = A:U64 B:U64 u:U64[k+1]
```

Every index is checked against the active list, oldest first. The extra supports may refer to the current failure or any ancestor. Each uses the prefix length of the **referenced** failure. At most 256 extra supports are permitted per child. A child, including its leading support, comparisons and extras, corresponds to a single event in the Lean replay. The two root events have no incoming support.

The C++ implementation limits support fields to $`2^{41}`$, leaf multipliers to $`2^{50}`$ and depth to 160. All row entries have magnitude below $`2^{44}`$. Even allowing 24 terms per leaf and 24 partial sums, the accumulator has magnitude below $`2^{104}`$. Each side of the norm test is below $`2^{104}`$. The implementation uses signed 128-bit integers for both. Python and Lean use arbitrary-precision integers.

### Framed proof

`expand --packets` adds a header with `payloadBytes:U32` and `goals:U32` to each consecutive payload, at event boundaries. Concatenating the payloads gives the raw proof. A payload is nonempty and at most $`2^{24}`$ bytes. A goal count of zero processes the payload on the active stack. A positive count requires it to close that many top goals exactly, leaving the rest untouched. This allows parallel checking. The modules `Packets` and `Transport` justify this alternative replay.

## Regenerating supports

The compact file fixes a choice of plans. The linear programs in `engine/` only propose witnesses. Write $`y_i=s_i-s_{i+1}`$ with the coordinate just beyond the active range set to zero. For a path with row coefficients $`r_j`$, the expander seeks a point of large margin $`t`$ under the constraints

```math
\sum_i y_i=1,\qquad y_i\ge w_it,\qquad (r_j\cdot s)/D\ge b_jt.
```

The objective is to maximize $`t`$. Positive weights $`w_i`$ are tabulated in `lp.hpp`, approximately $`0.5/(i+1)^{0.4}`$. The row scales are in `types.hpp`. The code updates a small dual simplex tableau as rows are added. It may stop early when it obtains an integer contradiction. Otherwise it tests the candidate against previous failures and adds a supporting inequality for a violated failure. It normally permits 20 refinement steps for an internal child and 240 for a proposed leaf. The compiler flags in `Makefile` keep floating-point contraction disabled. A different numerical path may find an earlier closure, produce different bytes or fail to expand the tree.

Every proposed support and every leaf must pass the integer tests above. No solver status, objective, real-valued sample or tolerance is evidence of coverage. The proof also has a direct kernel replay from integer events, described in [the verification guide](README.md).
