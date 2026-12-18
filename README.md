# Near-linear hardness for the rank-one problem in matrix spaces over finite fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Verification](VERIFY.md) · [Machine-readable results](metadata/results.json) · [Citation](CITATION.cff)

**Fix a finite field and any $0<\epsilon<1$.** A deterministic polynomial-time reduction maps satisfiable 3-SAT instances to matrix spaces containing a rank-one matrix. On unsatisfiable instances every nonzero member has rank strictly greater than $N^{1-\epsilon}$.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, software, Lean formalization, manuscript and review. [Contribution details and limitations](AI_USE.md). Independent human review is outstanding.

## What the result covers

The input to the rank problem is an independent basis of a nonzero linear space of square matrices. The question concerns the minimum rank among **nonzero** members of its span. The bound measures the side $N$ of the printed matrices. The polynomial time bound uses the length of the encoded 3-SAT instance.

The reusable step turns a length-$n$ linear code into $n$-by-$n$ matrices. A short codeword selects columns that can all use one polynomial. A folded Wronskian bounds how many columns can be nonzero in low rank. The gap loss is at most $2\lceil\log_{|F|}(n^2+1)\rceil$ before the identity-line convention.

Sections 2 and 3 combine this with [Hair and Sahai, Theorem 1.6](https://arxiv.org/abs/2612.12869). The formal proof builds the necessary distance instance directly. See [Guruswami, Ren and Tang](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.19) for the earlier promise problem. The reduction is asymptotic and has enormous constants. No separation of P and NP is claimed.

## How to check it

Lean proves the reduction from signed three-slot clauses with binary variable names to a dense basis on a deterministic binary-stack machine. The usual inference of NP-hardness uses the standard NP-completeness of 3-SAT externally. The machine theorem includes neither symmetry nor the stronger one-input-bit-per-generator restriction.

* [`HardRank.Named.machine_rank_one_gap`, `HardRank.dense_unique`](lean/uniform-lean/UMachine.lean)
* [`HardRank.Named.equivalent`](lean/uniform-lean/UNamed.lean)
* [`HardRank.CheckInput.uniform`](lean/uniform-lean/UDistance.lean)
* [`HardRank.rank_one_gap`](lean/uniform-lean/UOriginal.lean)

Begin with the [clause semantics](lean/uniform-lean/UNamed.lean), [input tree](lean/uniform-lean/UNameRead.lean), [bit encoding](lean/uniform-lean/UBits.lean), [dense output](lean/uniform-lean/UProblem.lean), [controller](lean/uniform-lean/UController.lean) and [machine theorem](lean/uniform-lean/UMachine.lean). The dependency list in `lean/check_lean.sh` supplies the first stage of the full checker. Run `scripts/verify.sh` for the complete result.

[Rebuild instructions](VERIFY.md) cover dependencies, commands and the [recorded Lean run](evidence/lean.log). Cite the [versioned preprint](https://github.com/joshnunley/rank-one-matrix-space-hardness/blob/v0.1.0/paper/paper.pdf) and give the tag or commit when referring to proof code. The repository is a public research draft. No priority claim is implied.
