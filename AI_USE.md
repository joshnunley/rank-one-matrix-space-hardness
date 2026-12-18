# Contributions and use of AI

**Near-linear hardness for the rank-one problem in matrix spaces over finite fields**  
Research preprint by Joshua Nunley, version 0.2.0

Joshua Nunley directed the research program, selected priorities, requested formal verification and authorized release under his name. The mathematical and editorial work involved extensive use of OpenAI Codex. The AI contribution extended to the substance of the research.

## Work performed with AI

AI work included deriving the folded determinant transfer, adapting the distance construction and proving the parameter estimates, developing a formal cost model, generating and debugging Lean proofs and auditing the quantifiers of the final machine statement.

Codex also prepared the manuscript, checked references, selected proof files and prepared the scripts, metadata and repository. The release workflow used fresh-context Codex reviewers to read the package apart from its development conversation. These checks may share errors with the original model. They do not constitute independent peer review.

The release preparation used GPT-6 through OpenAI Codex. The complete model and version history of earlier sessions is unavailable. No claim is made that the named author has independently verified every argument, line of code or attribution.

## What to verify

Lean proves the reduction from signed three-slot clauses with binary variable names to a dense basis on a deterministic binary-stack machine. The usual inference of NP-hardness uses the standard NP-completeness of 3-SAT externally. The machine theorem includes neither symmetry nor the stronger one-input-bit-per-generator restriction.

Lean checks formal statements relative to definitions and dependencies. Readers should compare those definitions with the intended mathematical question. Automation cannot certify novelty, bibliographic completeness or the absence of modeling mistakes. Please report corrections against a specific version and identify the relevant theorem or passage.

## Changes and review for v0.2.0

OpenAI Codex developed and formalized the common-factor proof, the column support equivalence and the count for the explicit update algorithm. It also implemented the five-coordinate example, reorganized the Lean dependencies, reran the proofs and rewrote the paper and guide.

A fresh-context Codex reviewer compared the distance transfer, folded-design hypotheses, example, machine statement, update count and supplementary results against the sources. This prompted a characteristic condition for Taylor trimming, explicit integer thresholds and precision about decoding, coefficient tests and stack depth. The reviewer ran the small example and checked module counts and hashes, without compiling Lean or verifying the literature independently.

The [verification notes](VERIFY.md) and [clean Lean replay](evidence/lean.log) document testing separately. The AI review did not establish priority or replace independent human review.

## Review record for v0.1.0

A fresh-context Codex reviewer compared the rank promise, quantifiers, input and output encodings, cost model and source theorem with the paper. The review led to a more precise description of the nonzero companion orbit, identification of the interpolation field and sample set, and separate links to the clause semantics and bit encoding. The review found no unresolved mismatch between the main theorem and the model. The inference of NP-hardness still invokes the standard external fact about 3-SAT.

The release preparation included a clean compilation of 227 local Lean modules, with 423 printed axiom reports. See [the replay log](https://github.com/joshnunley/rank-one-matrix-space-hardness/blob/v0.1.0/evidence/lean.log). This compilation was a separate step from the AI review.
