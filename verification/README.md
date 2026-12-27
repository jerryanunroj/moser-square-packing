# Checking the square packing proof

[Paper](../moser-square-packing.pdf) · [Integer checker](reference.py) · [Data specification](FORMAT.md) · [Lean theorem statements](lean/Paper.lean)

Run each block from this `verification/` directory unless indicated otherwise. Use Bash and require successful exits at every step. The integer replay checks the certificate for Lemma 6. The Lean build also checks the implications from the geometric definitions to the sharp universal constant.

## 1. Replay the integer certificate

The original witnesses are included in `Moser-events.xz`. Use Python 3.10 or later with the standard library and `xz`.

```bash
set -eo pipefail
xz -dc Moser-events.xz | python3 reference.py
```

The final line should read

```text
ACCEPTED 46419 splits 323200 leaves 796199 supporting rows
```

The proof concerns all ordered vectors of 24 real side lengths outside the region $`\mathcal G`$. Each test is an internal node. The checker reconstructs every branch and at each leaf verifies an integer contradiction from the inequalities on the path. Section 5 derives these rules. A plan may occur at more than one node.

| Starting case | Tests | Leaves | Supporting rows | Max. depth | Highest rank |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`a\ge c+d`$ | 6,676 | 44,696 | 96,675 | 33 | 24 |
| $`a\lt c+d`$ and $`a+d-b-c\lt s_5+s_6+s_7`$ | 39,743 | 278,504 | 699,524 | 35 | 24 |
| Both | 46,419 | 323,200 | 796,199 | 35 | 24 |

The construction uses the much smaller `layout.mos.xz`, which contains the plans and branches. Match these to the certificate with `python3 compare_layouts.py`. This checks the structure and prints the counts for each tree. Use `reference.py` above to verify the inequalities.

The compressed SHA-256 is `fb45d613875786c831a885d808cb143fd674823f01d6f2b0caeb5ee84eb8cf4f`. The 153,137,021 decompressed bytes have SHA-256 `526eb2f93e1f21e5141b960e8685cd0b8e37fb9674657343b28dd99d398d5bae`. Run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` to check the packaged files.

### Optional regeneration

On a little-endian machine with `make` and a C++20 compiler supporting 128-bit integers, one can regenerate the witnesses from the compact tree and run a separate C++ checker.

```bash
set -eo pipefail
make cpp
xz -dc layout.mos.xz | ./expand | ./check
```

Require the `VERIFIED` report. The expander uses floating-point linear programming to propose witnesses. Different machines can yield different witnesses, close a branch earlier or fail to regenerate the proof. Both checkers use only integer arithmetic. The first replay above avoids the numerical search entirely.

## 2. Build the full proof in the Lean kernel

Use a fresh copy of the package. Install `elan` and put it on the search path. The files [lean-toolchain](lean/lean-toolchain), [lakefile.toml](lean/lakefile.toml) and [lake-manifest.json](lean/lake-manifest.json) pin Lean 4.37.0-rc1, Mathlib and its dependencies. The first Lake command downloads the matching cache. Use Python 3.10 or later and `xz`.

```bash
set -eo pipefail
cd lean
lake exe cache get $(cat imports.txt)
RAW_PROOF=../Moser-events.xz bash kernel-check.sh 4 | tee kernel-build.log
```

The final integer sets the number of concurrent Lean processes. Allow several gigabytes of free disk space beyond Lean and Mathlib. Each worker may require several gigabytes of memory. For a smaller machine reduce the worker count. Omitting `RAW_PROOF` invokes the optional C++ regeneration.

The script prints the full path of a new directory under `lean/kernel/`. There `data.bin` holds the integer witnesses. Python proposes 276 consecutive sections. [Emit.lean](lean/kernel/Emit.lean) generates proof terms with literal events. The kernel checks short transitions by definitional equality. Theorems in [Replay.lean](lean/Moser/Replay.lean) compose them and preserve untouched suffixes. The final proposition `Reaches roots []` says that a finite sequence of legal events closes both roots.

The theorem `squares_verified` discharges the hypothesis `Verify.Verified` of the general argument in [Moser.lean](lean/Moser.lean). [Complete.lean](lean/kernel/Complete.lean) then proves the following results without any acceptance premise. Check the output for `Moser.Certified.family_constant` and the axioms `propext`, `Classical.choice` and `Quot.sound`. See [the recorded declarations](log/complete.txt).

| Declaration in `Moser.Certified` | Content |
| --- | --- |
| `family_constant` | Least universal area for indexed families of total area one |
| `packing_constant` | Corresponding statement for ordered sequences |
| `pack_family` | Coordinates in an enclosing rectangle for an indexed summable family |
| `finite_duo` | Two perpendicular shelf regions for finite lists at the sharp bound |
| `packing_stability` | Upper bound from the four largest squares for ordered sequences |
| `equality_iff` | Unique extremal proportions for ordered sequences |
| `sharp_profile`, `profile_maximizers` | Theorem 3 and its equality cases |
| `finite_coverage` | A passing prefix test outside the region handled by hand |

### Connecting the statements to the paper

Start with [Paper.lean](lean/Paper.lean). It collects the results in the form in which the paper states them, with no acceptance premise. The definitions behind them are `FamilyUniversal` in [Moser.lean](lean/Moser.lean), `Inside` and `Apart` in [Geometry.lean](lean/Moser/Geometry.lean), and `Duo` in [Bands.lean](lean/Moser/Bands.lean). The dimension statement `Moser.optimal_dimensions` in [Dimensions.lean](lean/Moser/Dimensions.lean) is independent of the certificate.

| Declaration in `Moser.Paper` | Content |
| --- | --- |
| `least_area`, `unique_family` | Theorem 1, for families in any order |
| `four_square_bound` | Theorem 2, including the existence of the minimum $`M`$ |
| `optimal_shapes` | Theorem 2, all optimal dimensions when $`F\ge RS`$ |
| `finite_shelves` | Theorem 2, columns and rows for finite families. The version for all families is `shelves` below |
| `deletion` | Deleting all but the four largest squares when $`M\gt RS`$ |
| `stability_max`, `stability_maximizers` | Theorem 3 |
| `inside_iff`, `apart_iff` | Containment and disjoint interiors in terms of point sets |

[Lemmas.lean](lean/Lemmas.lean) does the same for the lemmas, for finite and infinite families. It defines the rule that fills successive shelves and proves the bounds directly from it. `Shelved.admits` proves that an arrangement in columns and rows is a packing. The header says where to find Lemmas 1, 2 and 6.

| Declaration in `Moser.Lemmas` | Content |
| --- | --- |
| `block`, `shelf_bound` | Lemma 3 |
| `both_rectangles` | Lemma 4, both rectangles hold all the squares |
| `three_columns` | Lemma 5 |
| `continuation` | Lemma 7, keeping the plan and adding rows by the rule at the widths $`W`$ and $`1.007W`$ |
| `shelves` | Theorem 2, columns and rows for all families |

To check these files and [Manuscript.lean](lean/Manuscript.lean), enter the generated proof directory printed by the build, the one containing `Complete.olean`, and run

```bash
source ./paths.sh
lean -s262144 ../../Manuscript.lean
lean -s262144 ../../Paper.lean
lean -s262144 ../../Lemmas.lean
```

The theorem `Moser.Manuscript.seven_sides` proves the implication in Lemma 4 placing the input in $`\mathcal G`$. The theorem `Moser.Manuscript.prefix_24` extracts the explicit range $`1\le k\le23`$ in Lemma 6. A finite vector extends to a sequence by appending zeros. Lean indexes the first side by zero, so `s k` is the next side in the paper. The axiom reports for [Manuscript.lean](log/manuscript.txt), [Paper.lean](log/paper.txt) and [Lemmas.lean](log/lemmas.txt) list the same three axioms.

For infinite families the theorems in `Complete.lean` use compactness. The direct construction of the paper, which preserves the two shelf directions, is formalized in `Lemmas.lean`. For Proposition 1 only the rounding bound is formalized. The rest of the algorithm, the examples and Section 7 have separate arguments in the paper. The Python coordinate program is tested software.

### Recheck the full result

From the generated proof directory, in its original location, the following commands replay the modules, check a full export and print selected formulas.

```bash
set -eo pipefail
bash replay.sh
bash check-full.sh con-ron 4
bash check-full.sh con-leche 4
bash check-full.sh nanoda
python3 ../../inspect_export.py full.ndjson
```

The first command runs `leanchecker` on the generated modules. The next three use one export of the nine results in `Complete` and their transitive dependencies, including the finite proof. A pre-existing `full.ndjson` is reused. This file can occupy several gigabytes. [Recorded results](log/full-export.txt) refer to that export. The additional statements in `Manuscript.lean`, `Paper.lean` and `Lemmas.lean` are checked separately. The last command resolves binder indices for inspection.

## 3. Other checks

### Compare three implementations

This optional check needs the pinned Lean toolchain, a C++ compiler, `make`, `xz` and Python. It runs the C++ and native Lean checkers on the same regenerated integer stream. Mathlib is unnecessary for this step.

```bash
set -eo pipefail
make cpp native
python3 verify.py
python3 diagnostics.py
```

`verify.py` checks exit codes and compares totals. `diagnostics.py` tests that all three implementations, including Python, reject eight corrupted inputs.

### Check the general mathematical implication

With the pinned Lean toolchain one can check the smaller export in `lean/exports/`, which includes upstream license notices.

```bash
set -eo pipefail
cd lean
sh check-exports.sh --bundled
python3 inspect_export.py
```

The six checkers are Nanoda, the Lean kernel, leanchecker-paranoid, lean4lean, con-leche and con-ron. This export still requires the finite calculation as a hypothesis. For the unconditional result use the full build in item 2.

After fetching the Mathlib cache, the following commands build, audit and export the general implication from source.

```bash
set -eo pipefail
cd lean
lake build Moser
lake env lean Audit.lean
lake env leanchecker --verbose Moser
sh check-exports.sh
```

## 4. Reproduce the examples and obtain coordinates

```bash
python3 examples.py
python3 check_table.py
python3 pack.py sqrt3 1 1 1
python3 pack.py 50 36 36 24 13
python3 pack.py --file examples/width-a.txt
python3 pack.py --file examples/width-b.txt
python3 pack.py --linear --file examples/width-a.txt
```

[examples.py](examples.py) shows all five plans in Figure 5 and both widths in Table 1. [check_table.py](check_table.py) reads Table 3 from the adjacent paper source and independently enumerates shelf possibilities for the relaxed integer dimensions. It checks 1,246 widths and the 21 entries. The last column gives upper bounds, some deliberately loose. Section 7 proves them by hand. Neither script is needed for the proof.

[pack.py](pack.py) accepts positive sides as rationals, finite decimals, `sqrt3`, `1/sqrt3` and rational multiples such as `1/2*sqrt3`. The input file is whitespace-separated. The output gives lower left corners in input order, the cut, the method and exact areas. The program checks containment, separation, the cut and the area estimate. A true `certified_optimal` means the construction meets a proved lower bound. A false value leaves optimality undecided.

The ordinary version sorts. The `--linear` construction groups nearby ranks to achieve $`\max\{F,1.244S\}`$ as an upper bound, still at most $`CS`$. The linear bound counts arithmetic operations and comparisons for construction. Output validation uses a separate sort. Exact rational bit complexity and serialization are additional costs.

```bash
python3 test_pack.py --size 10 --random 4000
python3 test_grouped.py --large 100000
```

The first test combines fixed, exhaustive small and seeded random cases. The second includes 100,004 squares. Selected theorem statements, test reports and replay counts are under [log/](log/).
