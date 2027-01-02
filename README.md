# A Solution to Moser’s Square Packing Problem

**Jerry Anunrojwong** · Yale School of Management

[Paper on SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7870998) · [Paper (PDF)](moser-square-packing.pdf) · [LaTeX source](moser-square-packing.tex) · [Proof verification guide](verification/README.md)

## Reading the paper

Sections 1–5 prove the sharp constant and the four-square bound. Section 6 gives the sharp stability result and the linear-time construction. Section 7 explains why this particular test can need 23 squares plus the next side.

With total area $`S`$, let $`M`$ be the minimum enclosing area. Write $`a,b,c,d`$ for the four largest sides in decreasing order, padding with zeros, and $`F=\min\{(a+b)(a+d),(a+b+c)(c+d)\}`$. The bound is

```math
F\le M\le\max\{F,87S/70\}\le \frac{2+\sqrt3}{3}S .
```

The only extremal family has sides proportional to $`(\sqrt3,1,1,1)`$. Lemma 6 is the only computer-assisted step in the proof of the sharp constant. Its certificate contains 46,419 layout tests. The full Lean build also checks the certificate.

## Building the article

The source uses the supplied `informs3.cls` and `informs2014.bst` with [references.bib](references.bib). All diagrams are drawn in the source with TikZ. From this folder, use a TeX installation with pdfLaTeX, BibTeX and latexmk.

```bash
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build moser-square-packing.tex
cp build/moser-square-packing.pdf .
```

## Obtaining a packing

The program `pack.py` prints exact coordinates for a given list of sides. Add `--linear` for the linear-time construction in Proposition 1. Run

```bash
cd verification
python3 pack.py 50 36 36 24 13
python3 pack.py --file examples/width-a.txt
python3 pack.py --file examples/width-b.txt
python3 examples.py
```

The last command shows the five plans in Figure 5 and both widths in Table 1. The [verification guide](verification/README.md) describes the accepted inputs. The time bound concerns construction. Checking the output uses a separate sort.

## Checking the computation

The quickest check uses Bash, `xz` and Python 3.10 or later. From this folder, run

```bash
set -eo pipefail
cd verification
xz -dc Moser-events.xz | python3 reference.py
```

The checker should accept 46,419 tests, 323,200 leaves and 796,199 supporting inequalities. The [verification guide](verification/README.md) gives the full Lean build, the coordinate program and the scripts that reproduce the examples. [FORMAT.md](verification/FORMAT.md) specifies the data for readers writing a separate checker.

To check the files as distributed, run `shasum -a 256 -c SHA256SUMS` in this directory and again in `verification/` before rebuilding. On systems with GNU coreutils, `sha256sum -c SHA256SUMS` also works.

## Use of AI

ChatGPT and Claude assisted in developing the proof and the certificate and in drafting the manuscript. They produced the Lean formalization autonomously, with cross-model checks that its statements match the paper.

## License

Copyright 2026 Jerry Anunrojwong. The programs, the certificate and the Lean files are available under the [Apache License 2.0](LICENSE). The article, meaning its text, figures, LaTeX source and PDF, is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The files `informs3.cls` and `informs2014.bst` belong to their authors and are not covered by these licenses. The proof export in `verification/lean/exports/` includes material from Lean and Mathlib, with its [notices](verification/lean/exports/NOTICE.txt) alongside.
