# Near-linear hardness for the rank-one problem in matrix spaces over finite fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.2.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Verification](VERIFY.md) · [Machine-readable results](metadata/results.json) · [Released citation](CITATION.cff)

**Fix a finite field and any $0<\epsilon<1$.** A deterministic polynomial-time reduction maps satisfiable 3-SAT instances to matrix spaces containing a rank-one matrix. On unsatisfiable instances every nonzero member has rank strictly greater than $N^{1-\epsilon}$.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, software, Lean formalization, manuscript and review. [Contribution details and limitations](AI_USE.md). Independent human review is outstanding.

## How the proof works

Keep a codeword in each row. Give each column its own linear tests. A short word $v$ selects so few tests that one nonzero vector $u$ passes all of them. Then $uv^\top$ works. In the reverse direction, a folded Wronskian limits how many column tests any low-dimensional subspace can meet. Reading a nonzero row recovers a short codeword.

The side remains $n$ for a length-$n$ code. The gap loss is at most $2\lceil\log_{|F|}(n^2+1)\rceil$. If the resulting space is zero, the printer substitutes the identity line. The resulting promise concerns the minimum rank of **nonzero** matrices. The construction is asymptotic, has very large constants and permits general square matrices.

## Ways into the proof

| Question | Where to start |
| --- | --- |
| What changes when a single parity-check entry changes? | [Section 2](paper/paper.md#2-encoding-distance-by-rank) and the executable [five-coordinate example](examples/five.py) over $\mathbb F_{29}$ |
| Can I substitute a different code or a different set of column tests? | [Common factor and transfer](lean/DistanceRank.lean), [folded determinant](lean/FoldedRank.lean) and [exact criterion for column supports](lean/ColumnTests.lean) |
| How are the source checks produced in polynomial time? | [Guide to the direct proof](paper/guide.md) and [uniform transfer](lean/uniform-lean/UDistance.lean) |
| Where is the actual hardness reduction? | [Named clauses](lean/uniform-lean/UNamed.lean), [dense output](lean/uniform-lean/UProblem.lean) and [the final machine theorem](lean/uniform-lean/UMachine.lean) |
| How many rank-one updates does one comparison require? | [Section 5](paper/paper.md#5-an-optimal-sequence-of-rank-one-updates) and [the optimality theorem](lean/uniform-lean/UOptimal.lean) |

The paper uses Hair and Sahai's distance theorem for a short proof. The formal reduction constructs its own source instance following their methods. Lean ends at an explicit deterministic stack machine. The inference of NP-hardness uses the usual NP-completeness of 3-SAT externally. The separate length-dependent projection result is optional.

## Reproduce it

```sh
python3 examples/five.py
lake exe cache get
bash scripts/verify.sh transfer
bash scripts/verify.sh
```

See [verification instructions and version comparison](VERIFY.md) for dependencies and narrower checks. The [citation file](CITATION.cff) refers to [v0.2.0](https://github.com/joshnunley/rank-one-matrix-space-hardness/releases/tag/v0.2.0). This revision includes additional arguments and an updated [replay log](evidence/lean.log). No priority claim is implied.
