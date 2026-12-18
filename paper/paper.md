# Near-linear hardness for the rank-one problem in matrix spaces over finite fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**Abstract.** Fix a finite field and $0<\epsilon<1$. Given a basis of a nonzero space of $N$ by $N$ matrices, it is NP-hard to distinguish a rank-one member from minimum nonzero rank greater than $N^{1-\epsilon}$. The transfer from code distance preserves the side length and loses only a logarithmic factor in the gap. It uses a folded Wronskian to control the support of a low-rank matrix. We give a short proof using the distance theorem of Hair and Sahai. A separate Lean 4 proof constructs the needed code directly from 3-SAT and verifies the reduction through a polynomial-time finite machine.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematical reasoning, proof development, code, Lean formalization and writing. Fresh-context AI review is part of the release process. Independent human verification and peer review are outstanding. See [the contribution record](https://github.com/joshnunley/rank-one-matrix-space-hardness/blob/v0.1.0/AI_USE.md).

## 1. The rank-one promise

A diagonal embedding converts Hamming weight to matrix rank exactly. This misses the target when a YES word can have weight much larger than one but a YES matrix must have rank one. Here a short word selects the active columns of a matrix. All selected columns can use a single polynomial. The converse uses a folded Wronskian to count how many blocks of roots a low-dimensional space of polynomials can meet.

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

Guruswami, Ren and Tang established constant-gap NP-hardness for this promise over every fixed finite field. Their results with growing gaps use additional assumptions. Here even $N^{0.99}$ is an allowed threshold under the usual reduction from 3-SAT. Hair and Sahai's earlier rank result in their witness encryption preprint concerns another regime of primes and gaps. We use the minimum-distance construction of their December preprint and the folded Wronskian method of Guruswami and Kopparty. The contribution is the transfer to the rank-one promise and an end-to-end formal reduction.

Sections 2 and 3 give a short proof using the distance theorem as a cited result. Section 4 states what the finite machine actually does. The appendix is a guide to the separate Lean proof of the source step, where no code-hardness theorem is assumed.

## 2. Encoding distance by rank

**Lemma 2.** Let $C\subseteq F^n$ be a linear code specified by parity checks, $n\ge2$, $1\le T\le n$ and $D=\lceil\log_{|F|}(n^2+1)\rceil$. In deterministic polynomial time one can construct a linear space of $n$ by $n$ matrices with the following properties.

* A nonzero word in $C$ of weight at most $T$ yields a matrix of rank one.
* Every nonzero matrix of rank $r$ in the space yields a nonzero word of $C$ of weight at most $2DTr$.

**Construction.** Let $E$ be the degree-$D$ extension of $F$, and choose $\gamma\in E^*$ of order at least $n^2$. Put
$$
             b=\left\lfloor\frac{n-1}{D T}\right\rfloor.
$$
For $M\in F^{n\times n}$ let $p_i(X)=\sum_{j=0}^{n-1}M_{ji}X^j$. Impose the linear constraints
$$
 \begin{aligned}
            M_{j,*}&\in C &&(0\le j<n),\\
        p_i(\gamma^{bi+a})&=0 &&(0\le i<n,\ 0\le a<b).
 \end{aligned}
$$
Write each extension-field equality in base-field coordinates. The blocks of $b$ evaluation points are disjoint. If $b=0$ the second family is empty.

Given a nonzero word $v\in C$ of weight at most $T$, take the product $P$ of the minimal polynomials over $F$ of all points in its occupied blocks. Repetition is harmless. Each degree is at most $D$, so $\deg P\le T bD\le n-1$. Take $M$ to be its nonzero coefficient column times $v^\top$. This gives rank one. The right factor is exactly the original word.

For a fixed $F$, the extension size is at most $|F|(n^2+1)$. One can enumerate monic polynomials to find an irreducible one of degree $D$ by trial division, and then enumerate elements and check orders. Form the linear constraints and use elimination if a basis is needed. All steps are polynomial in $n$ and the input length.

### A seven-coordinate example

For a transparent illustration of the polynomial identities, use rational numbers, $\gamma=2$, $n=7$ and $T=3$. Then $b=2$. Suppose the code contains
$$
                    v=(0,1,0,1,0,1,0).
$$
Its nonzero entries are in positions 2, 4 and 6 when counting from one. Give position 1 the pair $1,2$, position 2 the pair $4,8$, and so on. A suitable polynomial is
$$
              P(X)=(X-4)(X-8)(X-64)(X-128)(X-1024)(X-2048).
$$
Its seven coefficients form a column $u$. The matrix has columns
$$
                       [\,0\quad u\quad 0\quad u\quad 0\quad u\quad 0\,].
$$
Each row is a multiple of $v$. Each nonzero column vanishes at its own two evaluation points. The three identical columns give rank one. Putting $v$ on a diagonal gives rank three.

The construction gives the solver **only the rules** for the allowed matrices, without revealing $v$, $P$ or the three positions. Any rank-one solution uses multiples of a single polynomial of degree at most six. Four occupied positions would force eight distinct roots, so at most three positions can be occupied. The determinant below extends this reasoning to several independent columns.

### Counting occupied columns

Suppose $M\ne0$ has rank $r$, and let $s$ be the number of its nonzero columns. A nonzero row gives a codeword of weight at most $s$. We show
$$
                       s\le 2DTr.
$$

If $r>b$, then $r\ge b+1\ge n/(DT)$, which suffices. Otherwise choose a basis $f_1,\ldots,f_r$ of the column polynomials over $E$, with distinct degrees, by elimination. Consider the determinant
$$
                 W(X)=\det\big(f_j(\gamma^a X)\big)_{
                            0\le a<r,\ 1\le j\le r}.
$$
Its coefficient at degree $\sum_j\deg f_j$ is a product of nonzero leading coefficients and a Vandermonde determinant at the distinct points $\gamma^{\deg f_j}$. Hence $W$ is nonzero of degree at most $r(n-1)$.

For a nonzero column $p_i$, its coordinates in the basis give a fixed nontrivial dependence of these evaluated columns at $X=\gamma^{bi+c}$ for **every** $0\le c\le b-r$. Indeed all $r$ consecutive values of $p_i$ then vanish. Distinct blocks and starts give distinct roots. Thus
$$
                 s(b-r+1)\le r(n-1),\qquad
                 s(b+1)\le r(n-1+s)\le r(2n-1).
$$
Since $b+1\ge n/(DT)$ this proves the claim. In particular the support of the codeword can be recovered by taking any nonzero row.

The same proof works after extending scalars. Use a common extension containing $\gamma$ and the new coefficients. The coordinate constraints still imply vanishing there. A nonzero word supported in a set of $s$ positions over an extension gives one on those positions over $F$ by solving the restricted homogeneous system over $F$.

If the computed space is zero, replace it by the span of the identity. This preserves completeness because a YES word would already have given a nonzero matrix. In the modified output, the second conclusion of Lemma 2 is required only for $r<n$. This is the precise transfer used by the machine. Homogeneous elimination yields an independent basis in either case.

## 3. The exponent and the promise

**Proof of Theorem 1.** Apply Hair and Sahai, Theorem 1.6 and Section 8.1, with a fixed rational loss $0<\delta<\epsilon/2$. Their reduction supplies checks for a code of length $n$ and a positive threshold $T$. Satisfiability gives a nonzero word of weight at most $T$. Unsatisfiability forces every nonzero word to have weight greater than $T n^{1-\delta}$. Their integer check matrix can be interpreted over the fixed field in question.

Take $n$ sufficiently large that $2D\le n^{\epsilon/2}$. Apply Lemma 2 with the identity convention. In the NO case a nonzero matrix of rank $r<n$ now satisfies
$$
  2DTr > T n^{1-\delta},\qquad
  r > n^{1-\delta}/(2D) \ge n^{1-\epsilon}.
$$
A full-rank matrix meets the strict bound since $n>1$. The printed side $N$ is $n$. On the YES branch the same side suffices, with no tensor powering.

There is only a bounded range of exceptional lengths for fixed $F,\epsilon$. On these lengths test all subsets of coordinates for a nonzero supported word by elimination. If $T\ge n$, simply test the code for nonvanishing. In either case output the span of a matrix unit for YES and the identity line for NO on side two. All steps are polynomial in the input length. NP-hardness follows by the NP-completeness of 3-SAT. A solver may behave arbitrarily outside the promise.

**Limits.** The result allows any fixed positive loss in the exponent. It does not settle a specified threshold $N^{1-o(1)}$, impose symmetry or give a practical reduction. The dimension of a printed basis is a separate parameter. No field arithmetic of variable bit cost is hidden in a fixed-field operation.

For perspective, a simple algorithm already works at the very top of the range. Write $q=|F|$. Given $1\le a<n$, restrict a candidate matrix to the first $a+1$ input coordinates. A rank-one map kills some hyperplane there. Enumerate the $(q^{a+1}-1)/(q-1)$ possible hyperplanes, solving linear equations each time for a nonzero allowed matrix that kills it. Any one found has rank at most $n-a$. Hence this decides rank one versus minimum nonzero rank greater than $n-a$ in $q^{O(a)}\operatorname{poly}(n)$ time on a basis input. This is polynomial when $a=O(\log_q n)$ at fixed $q$. The argument needs only the promise. A found matrix may itself have rank larger than one.

Thus the exponent is nearly optimal while a wide range of actual thresholds remains open in this comparison. There is no claim here of a tight multiplicative threshold for matrix rank.

## 4. The theorem checked on a finite machine

The entry point is `HardRank.Named.machine_rank_one_gap` in `UMachine.lean`. Fix $F$, any injection of $F$ into $w$ bits, and the loss. There are integers $d,c,k$ and a **single** machine, chosen before the formula, such that on every valid encoded instance of bit length $L$ its state after $c(L+1)^k$ ticks is halted, with precisely the output on the data stack and all auxiliary stacks empty. The output decodes uniquely to the side, the positive number of generators and a dense list of independent matrices satisfying Theorem 1.

### Source and output

The source has rows with three signed slots. A name in a slot is an arbitrary bit string. A row is either a disjunction or a flagged empty clause, which makes the instance false regardless of its stored slots. Repetition encodes shorter clauses. The list of no clauses is true. For $u$ the number of rows plus total name length across slots, the input length lies between $u$ and $48u+8$.

The machine uses a temporary variable for each slot. For every ordered pair of occurrences of the same name it adds an implication. Both directions occur, so all copies agree. A spare variable receives contradictory unit clauses if a row is flagged empty. The intermediate instance on $s$ variables is a vector of $8s^3$ bits. A bit at $(i,j,k,\alpha,\beta,\gamma)$ requires $x_i=\alpha$ or $x_j=\beta$ or $x_k=\gamma$ if set. These transformations charge for the names themselves. An integer written in binary is never treated as a free unary workspace bound.

The output tree has a unary side and basis length and the matrices in generator, row and column order, using the fixed field encoding. Equality of two such trees forces equality of both dimensions and all entries by `HardRank.dense_unique`. No test for malformed input strings is needed for this reduction.

### Why existence of a basis is insufficient

A separate circuit construction in the files allows each generator to depend on just one incidence bit after length-dependent preprocessing. The existence of such advice alone gives no uniform algorithm. Here the program sees the formula, builds the actual parity checks, solves the matrix equations by elimination and prints the output. No one-bit restriction is included in the machine theorem.

The intermediate language operates on binary trees with unary numbers, pairing, projections, successor, predecessor, branching, composition and bounded iteration. Programs have no instruction for accessing an arbitrary Lean function. The cost accounts for data sizes. The verified translation uses $1+4d$ binary stacks for a fixed depth $d$ and at most 100 controller ticks per unit of program cost. A tick can test for emptiness, read the top bit, push a bit or pop a bit. A fixed number of stacks can be stored on tapes with the head at each stack top, so the standard Turing-machine interpretation is polynomial. The formal development ends with the stack machine. The standard complexity-theoretic implications are external.

For the small extension in Lemma 2 the formal program searches companion recurrences and checks for a cycle through all $|F|^D-1$ nonzero vectors. An irreducible factor and its root justify the test in the proof. The program need not compute such a root. Field operations on $F$ use fixed finite tables. The polynomial determinant proof uses distinct lowest exponents, factors those monomials out and evaluates the residual determinant at zero. This gives the same Vandermonde argument as the leading-coefficient proof.

## Appendix. Inside the verified distance reduction

The following guide describes the source construction and identifies its proof obligations. It is intended for readers auditing the formal proof alongside Hair and Sahai, Sections 3 through 6 and 8.1. The short proof above needs only their Theorem 1.6. The formal proof establishes the required instance directly, including the quantitative slack, with no premise concerning the correctness of the cited preprint.

A *site* carries a table of coefficients in $F$ indexed by labels over an auxiliary field. A guard forbids a label by forcing its coefficient to zero. To compare two linear measurements at different sites, equate the sums of the coefficients on each pair of corresponding fibers. All these equations are linear in the entries over $F$. A consistent assignment puts a single one at each site. In the converse direction, cancellations are possible, and exact consistency of individual labels cannot be inferred just from the equations.

The starting labels are too long to enumerate. The algorithm represents the system by the dimensions, maps and guards. It repeatedly trades label length for more sites. It only prints the actual parity checks once the total number of entries is polynomial. We reset symbols in the appendix. In particular $T$ now denotes a field and $D$ a width.


### A. Parameters

For slack, take $\eta=\epsilon/8$ and fix a positive integer $a$ with $a\eta\ge40$. Only the integer is needed by the algorithm. Given $s$, take the **least** $u\ge20000a$ such that, writing $c=2^u$ and $b=c^2$, one has $b^b\ge s^a$. Take the first primes $p>b^{160}$ and $q>p^c$. Bertrand's postulate gives $p\le b^{161}$ and $q\le p^{c+1}$. Use $T=\mathbb F_p$ for the initial polynomial tests and $Q=\mathbb F_q$ for shortening. The coefficient field $F$ can have an unrelated characteristic.

`ScaleSearch` defines the three searches and verifies them, including $u^4\le2^u$. With $b_0=4^{20000a}$ and $K_0=b_0^{b_0}$, minimality and $(4b)^{4b}\le(b^b)^8$ for $b\ge4$ give

$$
 b^b\le(K_0+s^a)^8,\qquad
 p^{(a+14)b}\le (K_0+s^a)^{8\cdot161(a+14)}=:P.
$$

Every search may be made by successive trials including ordinary trial division. Every candidate, including every tested power up to the first success, is polynomially bounded in $s$ for fixed $a$. One need never construct $K_0$ as a separate input. The constant in this argument is far beyond practical sizes.

Use $h=6(ab+1)$, $B=6b^2$, $w_0=Bh+1$, capacity $p^{ab}$ and $L=p^4$. The initial interpolation width is $b^{40}$ and its error allowances are $b^{-70},p^{-8}$. The shortening rounds use width parameter $p^{c-2u^3}$ and error allowance $\mu=p^{-u^3}$. These interpolation counts and real bounds are for soundness only. In particular the algorithm never searches for interpolating relations.

For each width $D>(a+8)c$ set $t=\lfloor D/(8a)\rfloor+5$, $d=D-2t$, and replace $D$ by $D'=d+t+4$. `GeometricSteps` checks the integer iteration, $d-t\ge(a+2)c$, $8aD'+D\le8aD$, and its round bound. Starting at $D\le L\le2^{1288u}$ gives $r\le1288u\cdot 8a\le u^2$ rounds. `RoundRoom` checks interpolation room in characteristic $q$. `RoundCost` accounts for the growth of all tables and comparisons and the accumulated error, including $\mu(2\cdot1000(2L+3))^r\le p^{-8}$.

Write $\tau$ for the final number of tables and $n$ for the number of entries in them. The bounds used below are

$$
 p^{3b}\le \tau\le p^{5b},\quad
 \tau\le n\le p^{(a+14)b},\quad
 \max(s,p)^a\le n,\quad
 \tau n^{1-\eta/2}\le p^{ab}.
$$

The last inequality follows from $5+(a+14)(1-\eta/2)\le a$. `CommonConstruction` proves the size and gap assertions for the same layout for all inputs of length $8s^3$. `GapSlack` uses the explicit searches. `ScaleDegree` checks $2\lceil\log_{|F|}(n^2+1)\rceil\le p\le n^{\eta/2}$. Thus no bounded set of input lengths needs a special SAT solver.

### B. Describing the initial tables

A table has a vector space of possible labels. Its entry at a label is an element of $F$. The algorithm stores the **dimension** of the label space, linear maps comparing pairs of labels, and descriptions of allowed labels. Each local test reads at most four linear measurements, called a tag. The value of a test is a Boolean predicate of this tag, possibly using one modular test on the formula bits. Four is a fixed constant. Even a full lookup table on tags has polynomial size.

**Addresses and comparisons.** Put $v=3b$, $A=3+11v$, and $H=\{0,\ldots,b-1\}\subset T$. Give each variable its $b$ base-$b$ digits. Concatenate three such addresses for a clause. Use the points of $T^v$, their coordinate lines and coordinate planes. Enumerate all points and ordered direction pairs. Sort the two directions and zero the varying coordinates to identify equal faces. Equal directions specify a line. This gives at most $(1+v^2)p^v$ sites and $v^2p^v$ comparisons as in Sites and OuterSystem.

At every site use an array of $R=A(B+1)^2w_0$ scalars over $T$. Interpret the last index as coefficients of a polynomial of degree $<w_0$ in an auxiliary variable $Z$. The two indices of size $B+1$ are coefficients in the two varying directions. On a line only the first direction is used. At a point only the constant term is used. Set unused entries to zero.

For each point $x$ and directions $i,j$, compare the $(i,j)$ face with the $i$ line through $x$, using the point when $i=j$ on the smaller side. Restrict the larger face by substituting $(Z-x_j)^h$ in direction $j$. Use the sorted order of the two axes to pick the correct coefficient index. Compare coefficients through length $w_0+(B+1)h$, zero-extending the smaller side. `ArrayProjection` gives these linear maps. Across all sites only $2p+1$ types are needed, consisting of the two orientations at each scalar and one zero-extension map. Compute the matrices by applying the substitutions to coordinate units. All these coefficient arrays have polynomial length.

**Point conditions.** At a point $x$ substitute $Y_i=(Z-x_i)^h$ for the $v$ formal variables. Label components are three values $f_0,f_1,f_2$ and eleven sets of $v$ auxiliary values $g_{e,i}$. For each of the eleven expressions $E_e$, require

$$
 E_e(Y,f)=\sum_i V_i(Y_i)\,g_{e,i},\qquad V_i(Y_i)=\prod_{z\in H}(Y_i-z).
$$

The first expression is $f_0(f_0-1)$. The next two are $f_0-f_1$ and $f_0-f_2$, each multiplied by the indicator for equal variable indices in all three blocks. For each of the eight sign choices the expression is the clause indicator times the product of the three factors for false literals. A factor is $1-f_i$ for a requested true value and $f_i$ for a requested false value.

The indicator at a triple address $y$ is the product over coordinates $i$ and $z\in H\setminus\{y_i\}$ of $(Y_i-z)/(y_i-z)$. Sum these products over the diagonal or the indicated clauses. Each check is performed at all $Z\in T$. The difference has degree at most $4w_0<p$ by PointChecks, so the tests enforce a polynomial identity. The four measurements are the three values and the right side. They are linear functions of the label. The diagonal indicator is fixed. For a fixed tag, the clause check has the form

$$
 \sum_{i,j,k} W_{ijk} X_{ijk,\alpha\beta\gamma}=z \quad\text{in }T .
$$

In fact the product of three false-literal factors is a known scalar. Multiply each address weight by that scalar, even when it is zero. To generate the weights, evaluate the product directly with at most $3b^2$ factors per triple. Neither a dense expansion in $3b$ variables nor an enumeration of all formulas is needed. Fixed truth values can use zero weights and target zero or one. See ClauseQueries and CommonTests.

**Other conditions.** On a line in a direction outside block $i$, require that $f_i$ have the same value at all $p$ substitutions for that direction. Compare the univariate coefficients. The padding and line-flatness equations define a linear subspace. Reduce each such system to at most $R$ rows by elimination, and fill any unused rows with zeros. There is no additional condition on a plane. Pad the point and line tests so that there are $J=R+11p$ local tests per site. A satisfying assignment, its interpolating polynomials and their quotient witnesses appear only in the completeness proof. The algorithm does not construct them.

**Changing the alphabet.** Inject $T$ into $Q$ by canonical residues. This need not preserve addition. Store the $R$ input coordinates, and for every scalar comparison output or tag measurement store the $R+1$ successive partial sums in $T$ of the defining linear form, starting with zero. Encode each stored scalar by the injection. In detail, let

$$
 U=A(B+1)(w_0+(B+1)h),\quad
 M=(2p+1)U+4J,\quad D=R+(R+1)M.
$$

The register vector belongs to $Q^D$. Check that each input is in the image, each first sum is zero and each next sum is the encoded update from the previous sum and one input. Each gate reads at most three coordinates. On an invalid encoded scalar use any fixed default when decoding. The input and update tests exclude every such value from a valid record. The terminal tests read four final sums. Comparison maps simply select the relevant final sums and pad with zeros to dimension $D$. RunningSums and TemplateRecode verify uniqueness of the entire record and the tests. ProgramBounds gives $D\le L$ and the local count bound. Computing the matrices, even by dense elimination, is polynomial. At this point $q^D$ may be too large to enumerate.

### C. One round of shortening

For the parameters of part A, the following operations implement the layout of CommonRound. At entry, comparisons are between outputs of two $D$ by $D$ maps over $Q$. Each predicate consists of four linear measurements and a table on $Q^4$ returning one modular test of part B. All coordinates, bases, reindexings and tie breaks can be chosen lexicographically. Use first available pivots in elimination.

**Factor a comparison.** To implement the output map $A_0$, start with $T_0=I$ and maintain $\ker T_0\subseteq\ker A_0$. If $T_0\ne A_0$, select a coordinate vector $x$ on which they differ. Put $W=T_0\ker(T_0-A_0)$. Then $T_0x\notin W$, since equality to $T_0y$ for a vector of agreement would imply $A_0x=A_0y=T_0x$. Solve for a linear form $\ell$ with $\ell(W)=0$ and $\ell(T_0x)=1$. If $A_0x$ is outside $W$ and $\ell(A_0x)=0$, solve for $g$ vanishing on $W$ with $g(A_0x)=1$ and add $g-g(T_0x)\ell$ to $\ell$. Replace

$$
 T_0\ \longleftarrow\ (I+(A_0x-T_0x)\ell)T_0.
$$

This preserves all agreements and adds $x$. For the kernel invariant, if a new kernel vector is $z$, let $\lambda=\ell(T_0z)$. Then $T_0(z-\lambda x)=-\lambda A_0x$ and $\lambda\ell(A_0x)=0$. For $\lambda=0$ the old invariant suffices. Otherwise $A_0x\in W$. Pick a vector of agreement $y$ with $T_0y=A_0x$. The old invariant applied to $z-\lambda x+\lambda y$ gives $A_0z=0$. Thus $D$ updates suffice including idle ones. LinearUpdates even shows that the minimum number is $\operatorname{rank}(I-A_0)$.

**Build the comparison graph.** Keep one node for each old site and a copy for each predicate, linked to its original. For each end of each comparison, make states $0,\ldots,D$ and an auxiliary node before each update. Link state zero to the original, each auxiliary node to its pre-update state by equality and to the next state by that update. Link the two terminal states by equality. Give a predicate node its four measurements and its test. Give an auxiliary node four copies of the scalar $\ell(x)$ and read the first copy for the update. Give ordinary states and original nodes zero tags. All nodes other than predicate copies have the constant true test. Direct links as in UpdatePlan, with the target always having zero tag. Each link then acts as $x\mapsto x+\Delta\,g(x)$ for a known linear $\Delta$ and source tag $g$.

**Short observations.** Identify $Q^D$ with coefficient vectors of polynomials of degree $<D$. For each $z\in Q$, successively apply $f\mapsto(X-z)f'-k f$ for $k=D-1,\ldots,D-t$. This yields a surjective map $S_z$ into $Q^{d+t}$ by TrimMap. At each node create one site per $z$, with label $(v,y)$ of width $d+t+4$ intended as $(S_zx,g(x))$. Generate three kinds of checks.

* For padding, choose a linear right inverse $R_z$ of $S_z$. Test $y-gR_zv\in g(\ker S_z)$. This uses only four measurements and elimination. Also test the old guard on $y$.
* For a link compare $(v+S_z\Delta y,0)$ with the target label at $z$.
* For each ordered pair of observations at one node let $f,g'$ denote the two full maps including tags. Compute a linear section $R$ of $g'$ on its image, extended to the whole space. Compute a projection $P_0$ with kernel $f(\ker g')$. Compare $P_0$ of the first label with $P_0 f R$ of the second. For labels in their respective images this equality holds precisely when the labels have a common preimage. LinearOverlap proves that this implementation also decodes to the cosets used by the soundness argument.

All three operations use matrices of polynomial dimension. In particular a choice of representative or a set of long labels in a proof is never a list the algorithm must generate. Query tables are copied or constructed from four-coordinate lookups. Network records the new checks. If the old count of sites, predicates and comparisons is $S$, the new count is at most $20q^2(L+1)S$. The product bound of part A applies to every intermediate count because the same upper bound on the growth factor is at least one. Materialize each new program once. Expanding a recursive expression tree of all its old maps is unnecessary.

### D. The resulting code

The starting width is at least $p>b\ge(a+8)c$, so at least one round runs. At a final site the two predicates are a fixed padding test and a test on the four stored tag coordinates. For each of the $n=\tau q^{D_{\rm final}}$ entries evaluate the former and look up the latter. Replace a failed padding test by a constant false modular test. Thus exactly one modular equality suffices per entry. This is Template.last_guard.

At this point enumerate **all final labels**. For each comparison and each possible output label, equate the sums of the table entries in its two fibers. Construct the rows by addition on one side and subtraction on the other, including when the two tables coincide. Let $C_0$ be the kernel over $F$ of these fixed rows. There are at most $p^{5b}q^{D_{\rm final}}\le P^2$ such equations. A failed modular test forces the corresponding coordinate to zero. The resulting subcode $C_X$ is exactly the masked code. No switch enters the fixed rows.

The soundness and completeness conclusion of OneSpace, with the choices in GapSlack, is

$$
 \begin{aligned}
 \mathrm{SAT}&\ \Longrightarrow\ \exists v\in C_X,\quad 0<\mathrm{wt}(v)\le\tau,\\
 \mathrm{UNSAT}&\ \Longrightarrow\ \forall 0\ne v\in C_X,\quad
                    \mathrm{wt}(v)>\tau n^{1-\eta/2}.
 \end{aligned}
$$

The forward proof uses one occupied entry per table. The backward proof recovers an assignment from any nonzero word of weight at most the capacity. It handles cancellation in the sums above. In particular the procedure for generating the rows does not run the backward recovery algorithm.

The displayed margin is more than needed in Section 3. In the machine proof the parameters can be chosen directly for the desired loss. The program constructs the first stage in `USeed`, advances the layout in `UAdvance`, iterates in `URun` and emits a parity-check matrix in `UFinish`. The guard truth values can be computed before the final elimination.

### E. Why a short nonzero word decodes

Here are several details of the soundness proof. A list at a site is the support of its table with the associated nonzero coefficients. A discrepancy between two measurements counts positions at which the two pushed tables have unequal coefficients. The recovery lemmas track an upper bound on list size, a lower bound on the largest surviving list, and errors in comparisons and local tests. The lower bound matters because zero tables satisfy every homogeneous equation.

**1. Count single-label failures before averaging.** Let $Q$ be the field size, $p$ the characteristic, $S$ a set of polynomials of degrees below $D\le p$, and $h<p$ the number of ordinary derivatives including order zero. Choose an integer $\ell<p$ with

$$
|S|Q < (\ell+1)^{h+1}, \qquad R=(1+hD)\ell < Q.
$$

For jets of length $h$, the total numbers of lost distinct images and of labels involved in collisions, summed over evaluation points, are at most $|S|R$ and $2|S|R$. For a prime field, the integer part of $(|S|Q)^{1/(h+1)}$ gives the strict first inequality. Lean works directly with the inequalities, including the case of a perfect power.

Shift every derivative polynomial by $X^D$. This preserves all collisions and makes the shifted polynomials nonzero. In the interpolation box select a relation with minimum support. Some derivative exponent varies among its active monomials. Take the largest such coordinate $i$. If weighting each coefficient by its exponent at $i$ always gave another vanishing relation, subtracting a scalar multiple of the original would remove one monomial and leave another. The exponent bound prevents cancellation modulo the characteristic. Hence some label has a nonzero weighted polynomial. The first-order difference of the two substituted identities shows that every collision of this label is a root of that polynomial. The scaled product rule never divides by a coordinate value.

For a tuple of $m$ coefficients, choose such a label among the distinct first coefficients, then among the distinct second coefficients inside the chosen prefix, and continue. Every competitor first separates at one of these $m$ positions. A collision forces a jet collision there. The chosen leaf therefore has at most $mR$ bad points. Remove it and repeat. This replaces the weighting of prefix subtrees in Hair and Sahai. No balance among their sizes is assumed.

**2. Use a polynomial projection for shortening.** In a space of degree below $j+1$, use

$$
P \longmapsto (X-a)P'-jP.
$$

In the Taylor basis at $a$ the multiplier at index $i$ is $i-j$. Iterating $t$ times from dimension $d+t$ leaves a polynomial of degree below $d$. The kernel on that space consists of the multiples of $(X-a)^d$. At other points multiplicities drop by at most $t$. This proves the three-kernel direct-sum property and allows the jet estimate to be applied twice, on the distinct images at each stage. Extra additive measurements are retained as a common tag.

In Polar.Family.recover the full dimension bound is $d+2t$ with $d>t$. Repeated pair indices are allowed in the average and charged at most $M/Q$. The proof produces a table of support at most $M$ whose discrepancy at every index is at most $64(\mu M+e)$. Removing padding first changes pair errors to at most $3e$. Including the loss on the tested table gives $193(e+\mu M)$. Each recovered map costs at most $430(e+\mu M)$. For routes of length at most $L$, the common one-step multiplier $1000(L+1)$ covers the two chains, a predicate or a largest-list loss. These constants are upper bounds.

**3. Fit in a fixed coordinate order.** For this estimate $Q$ counts samples on each axis. In the initial system it equals $p=|T|$, and interpolation takes place over the rational function field $K=T(Z)$ on the distinct samples $(Z-x)^{h_{\rm depth}}$ for $x\in T$, with $h_{\rm depth}=6(ab+1)$. We use $h$ locally for the dimension. In dimension $h$ let $u=B+1$, $Q\ge128hu^2$, and $E\le1/(64hu)$. Set $\eta=1/(64hu)$, $\tau_0=\eta/h$, and $\theta=1/(32u)$. In a layer of dimension $j$ the permitted combined error is $(2h-j)\tau_0$. Passing to dimension $j-1$ adds $\tau_0$. Applying the averaging bound to the sum of the slice and crossing errors gives at least $u$ suitable slices. Interpolate their fits. The rough fit is within $1/2$, and the variance inequality

$$
z(1-z)\le 2E + hB/Q
$$

improves this to $z\le4E+2hB/Q$. The proof allows a different line prescription on every axis line. It only chooses the starting occurrence once. An initial, more restrictive choice of $\theta$ would have required a larger field for large $h$. The displayed choice is the one used by the checked proof.

**4. Recover identities off the sample grid.** The code extends the fitted tuple to functions on the whole field whose restrictions in each coordinate are polynomials of degree at most $B$. Each residual has individual degree at most $4B$. A nonzero value anywhere forces a sampled nonzero fraction at least $1-4hB/Q$. For a component that should be constant off its own block, fix a good sampled value of an outside coordinate by averaging. The difference from this fixed slice has small support on the sample grid and is therefore zero everywhere. The eleven equations then give Boolean values, equal copies and satisfaction of each signed clause at its own index triple.

### F. From local estimates to a global witness

After deleting invalid entries, a table with at most $N$ tests of error $e$ loses at most $(N+1)e$ in the tracked maximum-list guarantee, and comparisons have error at most $(2N+1)e$ by CircuitClean. WireMatching handles a wire that is injective only on allowed labels. SliceBudget and SliceDigits turn the jet collision bound for each parent list into averaged incidence failures. No union bound over all labels is needed.

GridExchange proves the endpoint distribution identity by permuting coordinates between independent points. BubbleOrder, Trails and LastLine put each desired direction last in turn. The prefix then gives a single prescription on a whole line with a defined fallback on failure. GridIncidences and IncidenceBudget verify the commuting comparisons, forward and reverse movements, and the average cost of each adjacent swap.

Write $j$ for dimension, $k$ for the guaranteed clean list size, $a_0$ for a bound per incidence, and $e_0\le a_0$ for cleaned comparison error. PointSupply yields mean point mass at least $k-2a_0-j(a_0+e_0)$. A single step costs at most $2a_0$ on average. PlaneSquare bounds a swap by $14a_0$. With at most $j$ swaps per direction, the sufficient inequality at $\delta=1/(64j(B+1))$ is

$$
 2ja_0 + j(2ja_0+14ja_0) < \delta\big(k-2a_0-j(a_0+e_0)\big).
$$

The compiled system has $j=3b$, $B=6b^2$. The generic estimates use the larger digit parameter $3b^2$ to cover both quantities. InitialDecode and TemplateOuter instantiate the local data and bounds with this choice. The resulting paths provide the line data for the fitting and decoding step in part E. This recovers one satisfying assignment.

## References

* V. Guruswami, X. Ren and S. Tang. [Strong Inapproximability for a Promise Rank Problem](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.19). *APPROX/RANDOM 2026*, LIPIcs **392**, Article 19. See Theorem 1.2.
* I. M. Hair and A. Sahai. [Resolving the Hardness of Approximation Factor for the Euclidean Shortest Vector Problem and More](https://arxiv.org/abs/2612.12869v1). arXiv:2612.12869v1 (2026). See Theorem 1.6 and Sections 3 through 6 and 8.1.
* V. Guruswami and S. Kopparty. [Explicit Subspace Designs](https://www.math.utoronto.ca/swastik/subspace-designs.pdf). 2013. See Section 4.1 and Appendix A.
* I. M. Hair and A. Sahai. [Witness Encryption via Prime-Order Generic Groups](https://arxiv.org/abs/2609.18275). arXiv:2609.18275 (2026). See Theorem 6.1.
