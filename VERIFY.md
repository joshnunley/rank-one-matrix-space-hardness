# Rebuilding the evidence

## Start with a five-coordinate calculation

Run `python3 examples/five.py` with no dependencies. The script eliminates over $\mathbb F_{29}$, checks all 31 nonempty column supports for both codes and verifies a rank-two matrix by its rows and columns. The minima are one and two. This illustrates Section 2. The asymptotic result does not depend on the sample.

## Lean

Use Bash, Python 3.9 or later, Git, elan and a SHA-256 utility (`sha256sum` or `shasum`). The project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Allow several GB for the Mathlib cache. Start at the repository root and run `lake exe cache get`. Then choose the scope to check.

| Command | Local modules | What the last module establishes |
| --- | ---: | --- |
| `bash scripts/verify.sh transfer` | 2 | The algebraic reduction for arbitrary linear codes, including finite-field existence |
| `bash scripts/verify.sh design` | 3 | The transfer plus the exact support criterion and the folded subspace design |
| `bash scripts/verify.sh machine` | 186 | The full named-clause reduction on a finite machine |
| `bash scripts/verify.sh` | 230 | The machine first, then every supplement including update optimality |

The default is the complete run. Each command checks [source hashes](evidence/lean.sha256) before compiling in a fresh temporary directory. [The planner](scripts/module_order.py) follows imports from a chosen entry point. For example, `python3 scripts/module_order.py machine` prints the exact paths in order. [The checker](lean/uniform-lean/check.sh) rejects proof placeholders and checks the printed axiom reports against `propext`, `Classical.choice` and `Quot.sound`. A plain `lake build` skips these checks.

**Evidence for this version.** The [clean run](evidence/lean.log) reached `HardRank.Named.machine_rank_one_gap` after 186 modules and 345 printed reports, then completed all 230 modules and 431 reports. It used the pinned toolchain with an available Mathlib cache. These counts refer to printed reports. Lean checks all declarations when compiling their files. For integrity checks on the remaining files, run `shasum -a 256 -c evidence/artifacts.sha256`.

## What changed after v0.1.0

| Measure | [Release](https://github.com/joshnunley/rank-one-matrix-space-hardness/tree/v0.1.0) | v0.2.0 |
| --- | ---: | ---: |
| PDF pages | 12 | 6 |
| Lines in `FoldedRank` and `DistanceRank` | 666 | 585 |
| Local modules imported by `UMachine` including itself | 222 | 186 |
| Lines in those modules | 22,912 | 20,103 |
| Local modules in the complete distribution | 227 | 230 |
| Total Lean source lines | 23,252 | 23,413 |

Line counts include comments and blank lines. Reproduce the current import totals with `python3 scripts/module_order.py machine | wc -l` and `python3 scripts/module_order.py machine | while IFS= read -r f; do cat "$f"; done | wc -l`. The new PDF focuses on the transfer, machine statement and update lemma. The detailed source construction moved to the [companion guide](paper/guide.md).

* **Algebra.** Rank-nullity on the support replaces the product of minimal polynomials. [FoldedVariants](lean/FoldedVariants.lean) retains the auxiliary product lemma and rectangular estimates. [ColumnTests](lean/ColumnTests.lean) proves the converse to the column-space test without any row-code restriction.
* **Machine.** Shared input definitions and tests now precede the optional results that use them. The uniform reduction can be checked without the length-dependent advice argument. See the [statement and dependencies](paper/guide.md).
* **Updates.** [LinearUpdates](lean/LinearUpdates.lean) provides a single kernel-preservation argument for the existence proof and the coordinate algorithm. [UOptimal](lean/uniform-lean/UOptimal.lean) proves that this algorithm makes exactly $\operatorname{rank}(I-A)$ nonzero displacements. The printed machine still allows idle steps.

The entire repository grew slightly because the optional results were retained and new proofs were added. Consult [AI_USE.md](AI_USE.md) for review boundaries.

## Typeset the paper

The [Markdown source](paper/paper.md) includes the bibliography and disclosure. The PDF additionally uses the author, title and running heads in [results.json](metadata/results.json). Use Python 3.11, Pandoc 3, and a full TeX Live installation with pdfLaTeX.

```sh
python3 -m venv .venv
.venv/bin/pip install -r paper/requirements.txt
.venv/bin/python paper/render.py
```

The typeset output can differ in font metrics, PDF metadata and line breaks across installations.
