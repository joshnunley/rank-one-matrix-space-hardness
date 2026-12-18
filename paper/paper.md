# Near-linear hardness for the rank-one problem in matrix spaces over finite fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.2.0

**Abstract.** Fix a finite field and $0<\epsilon<1$. Given a basis of a nonzero space of $N$ by $N$ matrices, it is NP-hard to distinguish a rank-one member from minimum nonzero rank greater than $N^{1-\epsilon}$. Our reduction from code distance preserves the side length. A short codeword selects few enough columns to share a common factor. A folded Wronskian bounds the number of positions a low-dimensional column space can occupy. The resulting gap loss is at most logarithmic. We give a short proof using Hair and Sahai's distance theorem and a Lean 4 proof that builds the code directly from 3-SAT.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, proofs, code, Lean formalization and writing. A separate Codex session reviewed this version. See the [contribution and review record](https://github.com/joshnunley/rank-one-matrix-space-hardness/blob/v0.2.0/AI_USE.md). Independent human verification and peer review remain open.

## 1. The rank-one promise

Putting a codeword on a diagonal turns weight $T$ into rank $T$. We want rank **one** even when $T$ grows. Instead, use the word as the right factor of an outer product. We can constrain the columns separately because every row of the product is already a codeword.

**Theorem 1.** Fix a finite field $F$ and a real $0<\epsilon<1$. There is a deterministic polynomial-time map from 3-SAT to independent bases of nonzero linear subspaces $L\subseteq F^{N\times N}$, with $N>1$, satisfying
$$
\begin{aligned}
 C\text{ satisfiable}&\quad\Longleftrightarrow\quad
    \exists M\in L,\quad\operatorname{rank}M=1,\\
 C\text{ unsatisfiable}&\quad\Longrightarrow\quad
    \forall M\in L\setminus\{0\},\quad\operatorname{rank}M>N^{1-\epsilon}.
\end{aligned}
$$
Thus distinguishing these cases is NP-hard. Rank is taken over the base field. The exponent measures the matrix side. Running time is measured in input bits, and the machine writes every basis entry.

Guruswami, Ren and Tang established constant-gap NP-hardness for this promise over every fixed finite field. Their results with growing gaps use additional assumptions. Here even $N^{0.99}$ is an allowed threshold under the usual reduction from 3-SAT. Hair and Sahai's earlier rank result in their witness encryption preprint concerns another regime of primes and gaps. We use the minimum-distance construction of their December preprint and the folded Wronskian method of Guruswami and Kopparty. The contribution is the transfer to the rank-one promise and the end-to-end formal reduction.

**Two routes to the distance gap.** Sections 2 and 3 use Hair and Sahai's theorem as a black box. Sections 4 and 5 describe the direct formalization, including an optimal sequence of rank-one updates inside the reduction. The companion `paper/guide.md` gives the full parameter choices and a map to the Lean files.

## 2. Encoding distance by rank

**Lemma 2.** Fix $F$. Let $C\subseteq F^n$ be given by dense parity checks, $n\ge2$. Take an integer $1\le T\le n$ and put $D=\lceil\log_{|F|}(n^2+1)\rceil$. In deterministic time polynomial in $n$ and the check description one can construct a linear space of $n$ by $n$ matrices with the following properties.

* A nonzero word in $C$ of weight at most $T$ yields a matrix of rank one.
* Every nonzero matrix of rank $r$ in the space yields a nonzero word of $C$ of weight at most $2DTr$.

### One shared factor

Let $V=F^n$ and let $K_i\le V$ be the permitted space for column $i$. Write $e_i$ for the $i$th coordinate vector. The entire construction is the intersection
$$
 L=(V\otimes C)\ \cap\ \bigoplus_{i=0}^{n-1} K_i\otimes F e_i.
$$
The first space requires every row to belong to $C$. The second tests each column separately.

If $0\ne v\in C$ has support $S$, a matrix $uv^\top$ belongs to $L$ exactly when $u$ belongs to every $K_i$ for $i\in S$. In particular a nonzero $u$ exists whenever
$$
                      \sum_{i\in S}\operatorname{codim} K_i<n .
$$
Stack defining equations for the indicated spaces and apply rank-nullity. This argument also works for any matrix height in place of $n$.

In the other direction, let $U$ be the column space of $M\in L$. An occupied column $i$ gives a nonzero vector in $U\cap K_i$. Thus bounding the number of $K_i$ that $U$ meets nontrivially bounds the weight of **every row**. This geometric test is exact for the column conditions alone. Given any such $U$, choose one nonzero vector in each desired intersection and put zero elsewhere. The resulting matrix has rank at most $\dim U$. Its rows need not belong to a prescribed code.

### The choice of column spaces

Let $E/F$ have degree $D$ and choose $\gamma\in E^*$ of order at least $n^2$. Read $u$ as the polynomial $p_u(X)=\sum_{j=0}^{n-1}u_jX^j$. Put
$$
 b=\left\lfloor\frac{n-1}{DT}\right\rfloor,\qquad
 K_i=\{u:p_u(\gamma^{bi+a})=0\ \text{for }0\le a<b\}.
$$
Each block costs at most $bD$ base-field equations. For $|S|\le T$ their total cost is at most $TbD\le n-1$. This proves the first assertion with the original word as right factor. When $b=0$ all column tests are empty.

For fixed $F$, the extension has size at most $|F|(n^2+1)$. Enumerate monic polynomials of degree $D$ and use trial division to find an irreducible one. Enumerate field elements to find a suitable $\gamma$. Both searches, expansion into base-field coordinates and elimination take polynomial time.

### Counting the intersections

Let $U$ have dimension $r>0$ and meet $s$ of the $K_i$ nontrivially. Choose an echelon basis of polynomials $f_j=X^{d_j}g_j$ with distinct lowest exponents $d_j$ and $g_j(0)=1$. The folded Wronskian with the column factors $X^{d_j}$ removed is
$$
 W(X)=\det\big((\gamma^{d_j})^a\,g_j(\gamma^a X)\big)_{0\le a<r,\ 1\le j\le r}.
$$
At zero this is a Vandermonde determinant on distinct powers of $\gamma$. Thus $W$ is nonzero and has degree at most $r(n-1)$.

For each such $i$, some $0\ne\sum_j c_j f_j$ vanishes on the whole block. At a start $x=\gamma^{bi+t}$ with $0\le t\le b-r$, its first $r$ consecutive evaluations vanish. The matrix defining $W(x)$ therefore kills the nonzero vector $(c_jx^{d_j})_j$. Distinct starts give distinct roots, since all exponents lie below $bn\le n^2$. Counting starts, with zero starts for $r>b$, gives
$$
 s\max(0,b+1-r)\le r(n-1),\qquad
 s(b+1)\le r(n-1+s)\le 2rn .
$$
Now $b+1\ge n/(DT)$, hence $s\le 2DTr$. Apply this to the column space of a nonzero matrix in $L$ and take any nonzero row. This proves Lemma 2.

The same bound holds over an extension of $F$. Work in a common overfield containing $\gamma$. The expanded equations still imply the evaluation equations. If the restricted parity checks have a nonzero solution over the extension, they have a nonzero solution over $F$ by elimination. Its support may shrink.

### One changed check over the field of 29 elements

Take $n=5$, $T=2$, $\gamma=2$, where $2$ has order $28$. Then $D=1$ and $b=2$. Let $C$ be the kernel of
$$
 H_\lambda=\begin{pmatrix}1&1&1&1&1\\0&\lambda&2&3&4\end{pmatrix}.
$$
For $\lambda=0$, the word $(1,-1,0,0,0)$ selects the first two blocks. Their four tests on five unknowns leave a common factor. For example,
$$
 p_u(X)=(X-1)(X-2)(X-4)(X-8),\qquad u=(6,25,12,14,1)^\top .
$$
The matrix $[u,-u,0,0,0]$ has rank one.

For $\lambda=1$, any two check columns are independent. Every nonzero word needs at least three positions. A rank-one matrix would need a single nonzero polynomial of degree at most four with six roots. Rank two is attained. Set the last column to zero. The five rows now live in a two-dimensional code, giving ten free scalars subject to at most eight block equations. A nonzero solution exists and has rank at most two. This example illustrates the mechanism at small size. The script `examples/five.py` checks all 31 nonempty supports.

## 3. The exponent and the promise

**Proof of Theorem 1.** Fix a rational $0<\delta<\epsilon/2$. Hair and Sahai, Theorem 1.6 and Section 8.1, supply a code of length $n$ by integer checks and a positive integer threshold $T$. Over the chosen field, satisfiability gives a nonzero word of weight at most $T$. Unsatisfiability forces every nonzero word to have weight greater than $T n^{1-\delta}$.

For $1\le T<n$ and $n>1$ large enough that $2D\le n^{\epsilon/2}$, use Lemma 2. A YES instance gives rank one. On a NO instance, every nonzero matrix has rank $r$ satisfying
$$
 T n^{1-\delta}<2DTr,\qquad r>n^{1-\delta}/(2D)\ge n^{1-\epsilon}.
$$
If $L=0$, output the identity line. This can occur only on a NO instance, and $n>n^{1-\epsilon}$. In both cases print an independent basis on side $N=n$.

For bounded exceptional lengths, test every subset of at most $T$ coordinates for a nonzero supported word by elimination. For $T\ge n$ test whether the code is nonzero. Print a matrix-unit line for YES or the identity line for NO on side two. These steps take polynomial time for fixed $F,\epsilon$. NP-hardness follows from the NP-completeness of 3-SAT.

**Range of the result.** The loss $\epsilon$ is fixed. The proof gives no specified threshold of the form $N^{1-o(1)}$. The construction allows general square matrices and has very large constants. The basis size is a separate parameter.

At the top of the range there is an elementary algorithm. Given $1\le a<n$, a rank-one map kills some hyperplane inside the span of the first $a+1$ coordinate vectors. Enumerate all $(|F|^{a+1}-1)/(|F|-1)$ such hyperplanes and test by elimination whether a nonzero allowed matrix kills one. Any matrix found has rank at most $n-a$. This decides the promise with NO threshold $n-a$ in polynomial time for $a=O(\log_{|F|}n)$.

## 4. The finite machine

The entry point is `HardRank.Named.machine_rank_one_gap` in `UMachine.lean`. Fix $F$, any injection of $F$ into $w$ bits, and the loss. There is a **single** machine with a fixed number of stacks and constants $c,k$ chosen before the formula. On every valid encoded instance of bit length $L$, its state after $c(L+1)^k$ ticks is halted, with precisely the output on the data stack and all auxiliary stacks empty. The output decodes uniquely to the side, the positive number of generators and a dense list of independent matrices satisfying Theorem 1.

The intermediate language has binary trees, unary numbers, projections, branching and bounded iteration. Its cost charges for data sizes. The verified compiler uses $1+4d$ binary stacks where $d$ is one plus the maximum nested call depth and at most 100 ticks per unit of program cost. A tick can inspect or modify a stack top. The standard simulation of finitely many stacks by tapes and the NP-completeness of 3-SAT are external to the Lean theorem.

### Source and output

The source has rows with three signed slots. Names are arbitrary bit strings. A row is either a disjunction or a flagged empty clause, which makes the instance false regardless of its stored slots. Repetition encodes shorter clauses. The list of no clauses is true. For $u$ the number of rows plus total name length across slots, the input length lies between $u$ and $48u+8$.

The machine uses a temporary variable for each slot. For every ordered pair of occurrences of the same name it adds an implication. Both directions occur, so all copies agree. A spare variable receives contradictory unit clauses if a row is flagged empty. The intermediate instance on $s$ variables is a vector of $8s^3$ bits. A bit at $(i,j,k,\alpha,\beta,\gamma)$ requires $x_i=\alpha$ or $x_j=\beta$ or $x_k=\gamma$ if set. These transformations charge for the names themselves. An integer written in binary is never treated as a free unary workspace bound.

The output tree has a unary side and basis length and the matrices in generator, row and column order, using the fixed field encoding. Equality of two such trees forces equality of both dimensions and all entries by `HardRank.dense_unique`. No test for malformed input strings is needed for this reduction.

### What the machine builds

For the formal proof we construct the source checks directly, following Hair and Sahai. At site $i$ a vector $c_i$ over $F$ has an entry for each possible label. Local tests set forbidden entries to zero. An edge comparing measurements $f,g$ at two sites imposes
$$
        \sum_{x:f(x)=z} c_i(x)=\sum_{y:g(y)=z} c_j(y)
        \quad\text{for every measurement value }z .
$$
One consistent label per site gives a word of weight equal to the site count $\tau$. Soundness has to handle cancellation in these sums. The proof recovers a satisfying assignment from any nonzero word of weight at most $\tau n^{1-\epsilon/2}$. The chosen scales also give $2D\le n^{\epsilon/2}$. The strict inequality for the NO case now follows by the calculation in Section 3.

Initially the labels are too long to enumerate. The program stores dimensions, linear maps and tests reading at most four field values. Each round shortens the labels at a controlled cost in sites and checks. Only at the final width does the program enumerate the labels, generate the parity checks and solve the matrix equations. A separate result about generators selected by single input bits uses length-dependent advice. The finite-machine theorem proves the dense-basis version.

For Lemma 2 the machine searches companion recurrences whose orbit from the first coordinate vector visits all $|F|^D-1$ nonzero vectors. A root of an irreducible factor justifies the orbit test in the proof. The recurrence itself uses only fixed base-field arithmetic.

## 5. An optimal sequence of rank-one updates

One step of shortening needs to express a linear map $A$ on a finite-dimensional vector space $V$ as successive maps $I+u\otimes f$, where $(u\otimes f)(z)=f(z)u$. Identity steps permit a fixed schedule. The following count applies even to singular $A$.

**Proposition 3.** Starting at $T=I$, visit the vectors of any ordered basis once. A coordinate already correct costs no change. The rule below reaches $A$ with exactly $\operatorname{rank}(I-A)$ nonzero updates. No such sequence uses fewer.

**Proof.** Maintain $\ker T\subseteq\ker A$. Let $B=\ker(T-A)$ be the vectors already correct and put $W=T(B)$. If the next basis vector $x$ needs a change, then $Tx\notin W$. Indeed, $Tx=Ty$ with $y\in B$ would imply $Ax=Ay=Ty$.

Choose a form $f$ killing $W$, taking value one on $Tx$, and nonzero on $Ax$ whenever $Ax\notin W$. To see that this is possible, first impose the first two conditions. If the last fails, choose $g$ killing $W$ with $g(Ax)=1$ and add $g-g(Tx)f$ to $f$. Set
$$
                T'=(I+(Ax-Tx)\otimes f)T .
$$
Then $T'x=Ax$ and agreement on $B$ persists. For $z\in\ker T'$, write $c=f(Tz)$. We have $Tz=c(Tx-Ax)$, hence $c f(Ax)=0$. If $c=0$ the invariant gives $Az=0$. Otherwise $Ax=Ty=Ay$ for some $y\in B$, so $z-c(x-y)\in\ker T$ and again $Az=0$.

Each change increases $\dim B$ by at least one. Agreement holds on a basis by the end, so at most $\dim V-\dim\ker(I-A)=\operatorname{rank}(I-A)$ changes occur. Conversely each difference $T'-T$ has rank at most one. Summing the differences gives the matching lower bound. The formal program retains the idle slots. The count is checked in `HardRank.Factor.optimal` in `UOptimal.lean`.

## References

* V. Guruswami, X. Ren and S. Tang. [Strong Inapproximability for a Promise Rank Problem](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.19). *APPROX/RANDOM 2026*, LIPIcs **392**, Article 19. See Theorem 1.2.
* I. M. Hair and A. Sahai. [Resolving the Hardness of Approximation Factor for the Euclidean Shortest Vector Problem and More](https://arxiv.org/abs/2612.12869v1). arXiv:2612.12869v1 (2026). See Theorem 1.6 and Sections 3 through 6 and 8.1.
* V. Guruswami and S. Kopparty. [Explicit Subspace Designs](https://www.math.utoronto.ca/swastik/subspace-designs.pdf). 2013. See Section 4.1 and Appendix A.
* I. M. Hair and A. Sahai. [Witness Encryption via Prime-Order Generic Groups](https://arxiv.org/abs/2609.18275). arXiv:2609.18275 (2026). See Theorem 6.1.
