# From named clauses to a dense matrix basis

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.2.0

This guide accompanies [the paper](paper.md). Its authorship and extensive [AI contribution](../AI_USE.md) are the same as the paper's. Review by a separate Codex session is documented there. Independent human review is outstanding.

## Which proof do you need?

* To reuse **the reduction from distance**, read [Sections 2 and 3](paper.md#2-encoding-distance-by-rank). [DistanceRank](../lean/DistanceRank.lean) needs no assumptions about how a code was produced. Its `common_factor` lemma takes arbitrary linear tests with a common output space. [ColumnTests](../lean/ColumnTests.lean) proves the exact support criterion before the row-code intersection. [RankEquations](../lean/RankEquations.lean) turns the intersection into one system. [UDistance](../lean/uniform-lean/UDistance.lean) supplies a uniform basis printer.
* To audit **the full reduction**, start at [UMachine](../lean/uniform-lean/UMachine.lean). The program, stack count and clock precede the formula quantifier. The only rank in the conclusion is over the fixed input field. Inspect [the semantics of a clause](../lean/uniform-lean/UNamed.lean), [the encoding](../lean/uniform-lean/UNameRead.lean) and [the dense output](../lean/uniform-lean/UProblem.lean) before reading the proof.
* To check **the update count**, read Section 5, [the shared pivot](../lean/LinearUpdates.lean), [the coordinate algorithm](../lean/uniform-lean/UFactor.lean) and [its optimality proof](../lean/uniform-lean/UOptimal.lean). A nonzero displacement changes the selected column. The printed schedule includes zero displacements. The count gives no improvement to the clock used in the main result.

## How the two distance arguments connect

The short proof quotes [Hair and Sahai, Theorem 1.6](https://arxiv.org/abs/2612.12869v1). Their ideas also inform the formal construction below. No correctness assumption about that preprint appears in Lean. In both routes the only information needed by the last rank calculation is a threshold $\tau$, a length $n>1$, and the two weight implications in [DistanceGap](../lean/PolynomialGap.lean), together with $2\lceil\log_{|F|}(n^2+1)\rceil\le n^{\epsilon/2}$.

In the actual program the source is a parity-check matrix. [UFinish](../lean/uniform-lean/UFinish.lean) establishes the bound for that very matrix, and [UDistance](../lean/uniform-lean/UDistance.lean) applies the transfer. The case of a zero matrix space needs care. The program substitutes the identity line, so its promise for a nonzero matrix permits either full rank or a supported codeword. See `CheckInput.Transfer`. No choice of a SAT witness is available to the algorithm.

| Stage | What to check |
| --- | --- |
| [Name conversion](../lean/uniform-lean/UNamed.lean) and [input length](../lean/uniform-lean/UListGap.lean) | The internal incidence vector preserves satisfying assignments and charges for binary names. |
| [Scales](../lean/ScaleSearch.lean) and [executable searches](../lean/uniform-lean/UScale.lean) | One polynomial bounds the parameter searches across all inputs. |
| [Initial layout](../lean/uniform-lean/USeed.lean) and [its implementation](../lean/uniform-lean/UEntry.lean) | A stage has a proof of the gap properties and algorithms for its entries. |
| [One round](../lean/uniform-lean/UAdvance.lean) and [iteration](../lean/uniform-lean/URun.lean) | The algorithm can access the next stage without listing all the old labels. |
| [Enumeration](../lean/uniform-lean/UDeck.lean) and [checks](../lean/uniform-lean/UCheckTable.lean) | Only at the final width do we need a polynomial bound on the label count. |
| [Extension orbit](../lean/uniform-lean/UOrbit.lean) and [matrix equations](../lean/uniform-lean/UTransfer.lean) | A companion recurrence represents all needed powers over the base field. |
| [Incidence theorem](../lean/uniform-lean/UOriginal.lean) and [list theorem](../lean/uniform-lean/UListGap.lean) | The program outputs an independent basis with positive size and the strict rank promise. |
| [Simulation](../lean/uniform-lean/USimulate.lean) and [machine theorem](../lean/uniform-lean/UMachine.lean) | The halted data stack is exactly the encoded output. The usual inference of NP-hardness uses 3-SAT externally. |

## Reading the detailed construction

Read A through D for the algorithm and E through F for why cancellation does not defeat it. In parts B through D we also describe how to keep the layout fixed for every incidence array of a given length. That additional property is used by the [separate projection construction](../lean/uniform-lean/UClaim.lean). The machine is allowed to compute guards from the whole formula and does not depend on that projection theorem.

A *site* carries a vector of coefficients in $F$ indexed by labels over an auxiliary field. For a measurement $f$, extend $e_x\mapsto e_{f(x)}$ linearly. The resulting map simply adds coefficients in each fiber. Each comparison in Section 4 equates two such linear images. Each forbidden entry gives one coordinate equation. This explains how tests on labels over two different characteristics yield a linear code over $F$.

For example, suppose the measurement identifies labels 1 and 2. Coefficients $(1,-1,0)$ then have zero image, even in characteristic two. Thus an equality of pushed vectors need not match individual labels. Completeness uses a single supported entry at each site. The harder soundness direction starts with an arbitrary nonzero vector satisfying the equations.

We reset symbols below. In particular $T$ denotes a field and $D$ a label width. The enormous bounds are for polynomial-time existence at fixed loss.

### A. Parameters

Let $\eta$ denote the loss used for the distance calculation. Take $\eta=\epsilon$ for the uniform construction. The separate projection argument reserves extra slack by using $\eta=\epsilon/8$. Fix a positive integer $a$ with $a\eta\ge40$. Only the integer is needed by the algorithm. For an incidence array on $s$ variables, take the **least** $u\ge20000a$ such that, writing $c=2^u$ and $b=c^2$, one has $b^b\ge s^a$. Take the first primes $p>b^{160}$ and $q>p^c$. Bertrand's postulate gives $p\le b^{161}$ and $q\le p^{c+1}$. Use $T=\mathbb F_p$ for the initial polynomial tests and $Q=\mathbb F_q$ for shortening. The coefficient field $F$ can have an unrelated characteristic.

[ScaleSearch](../lean/ScaleSearch.lean) defines the three searches and verifies them, including $u^4\le2^u$. With $b_0=4^{20000a}$ and $K_0=b_0^{b_0}$, minimality and $(4b)^{4b}\le(b^b)^8$ for $b\ge4$ give

$$
 b^b\le(K_0+s^a)^8,\qquad
 p^{(a+14)b}\le (K_0+s^a)^{8\cdot161(a+14)}=:P.
$$

Every search may be made by successive trials including ordinary trial division. Every candidate, including every tested power up to the first success, is polynomially bounded in $s$ for fixed $a$. One need never construct $K_0$ as a separate input. The constant in this argument is far beyond practical sizes.

Use $h=6(ab+1)$, $B=6b^2$, $w_0=Bh+1$, capacity $p^{ab}$ and $L=p^4$. The initial interpolation width is $b^{40}$ and its error allowances are $b^{-70},p^{-8}$. The shortening rounds use width parameter $p^{c-2u^3}$ and error allowance $\mu=p^{-u^3}$. These interpolation counts and real bounds are for soundness only. In particular the algorithm never searches for interpolating relations.

For each width $D>(a+8)c$ set $t=\lfloor D/(8a)\rfloor+5$, $d=D-2t$, and replace $D$ by $D'=d+t+4$. [GeometricSteps](../lean/GeometricSteps.lean) checks the integer iteration, $d-t\ge(a+2)c$, $8aD'+D\le8aD$, and its round bound. Starting at $D\le L\le2^{1288u}$ gives $r\le1288u\cdot 8a\le u^2$ rounds. [RoundRoom](../lean/RoundRoom.lean) checks interpolation room in characteristic $q$. [RoundCost](../lean/RoundCost.lean) accounts for the growth of all tables and comparisons and the accumulated error, including $\mu(2\cdot1000(2L+3))^r\le p^{-8}$.

Write $\tau$ for the final number of tables and $n$ for the number of entries in them. The bounds used below are

$$
 p^{3b}\le \tau\le p^{5b},\quad
 \tau\le n\le p^{(a+14)b},\quad
 \max(s,p)^a\le n,\quad
 \tau n^{1-\eta/2}\le p^{ab}.
$$

For the uniform proof see [cap_exponent](../lean/AchievedGap.lean), [loss_absorbed](../lean/ScaleDegree.lean) and [distance_of_deck](../lean/uniform-lean/UFinish.lean). The last inequality follows from $5+(a+14)(1-\eta/2)\le a$. For the fixed-layout version, [CommonConstruction](../lean/CommonConstruction.lean) proves the size and gap assertions for the same layout for all inputs of length $8s^3$. [GapSlack](../lean/GapSlack.lean) uses the explicit searches. [ScaleDegree](../lean/ScaleDegree.lean) checks $2\lceil\log_{|F|}(n^2+1)\rceil\le p\le n^{\eta/2}$. Thus no bounded set of input lengths needs a special SAT solver.

### B. Describing the initial tables

A table has a vector space of possible labels. Its entry at a label is an element of $F$. The algorithm stores the **dimension** of the label space, linear maps comparing pairs of labels, and descriptions of allowed labels. Each local test reads at most four linear measurements, called a tag. The value of a test is a Boolean predicate of this tag, possibly using one modular test on the formula bits. Four is a fixed constant. Even a full lookup table on tags has polynomial size.

**Addresses and comparisons.** Put $v=3b$, $A=3+11v$, and $H=\{0,\ldots,b-1\}\subset T$. Give each variable its $b$ base-$b$ digits. Concatenate three such addresses for a clause. Use the points of $T^v$, their coordinate lines and coordinate planes. Enumerate all points and ordered direction pairs. Sort the two directions and zero the varying coordinates to identify equal faces. Equal directions specify a line. This gives at most $(1+v^2)p^v$ sites and $v^2p^v$ comparisons as in [Sites](../lean/Sites.lean) and [OuterSystem](../lean/OuterSystem.lean).

At every site use an array of $R=A(B+1)^2w_0$ scalars over $T$. Interpret the last index as coefficients of a polynomial of degree $<w_0$ in an auxiliary variable $Z$. The two indices of size $B+1$ are coefficients in the two varying directions. On a line only the first direction is used. At a point only the constant term is used. Set unused entries to zero.

For each point $x$ and directions $i,j$, compare the $(i,j)$ face with the $i$ line through $x$, using the point when $i=j$ on the smaller side. Restrict the larger face by substituting $(Z-x_j)^h$ in direction $j$. Use the sorted order of the two axes to pick the correct coefficient index. Compare coefficients through length $w_0+(B+1)h$, zero-extending the smaller side. [ArrayProjection](../lean/ArrayProjection.lean) gives these linear maps. Across all sites only $2p+1$ types are needed, consisting of the two orientations at each scalar and one zero-extension map. Compute the matrices by applying the substitutions to coordinate units. All these coefficient arrays have polynomial length.

**Point conditions.** At a point $x$ substitute $Y_i=(Z-x_i)^h$ for the $v$ formal variables. Label components are three values $f_0,f_1,f_2$ and eleven sets of $v$ auxiliary values $g_{e,i}$. For each of the eleven expressions $E_e$, require

$$
 E_e(Y,f)=\sum_i V_i(Y_i)\,g_{e,i},\qquad V_i(Y_i)=\prod_{z\in H}(Y_i-z).
$$

The first expression is $f_0(f_0-1)$. The next two are $f_0-f_1$ and $f_0-f_2$, each multiplied by the indicator for equal variable indices in all three blocks. For each of the eight sign choices the expression is the clause indicator times the product of the three factors for false literals. A factor is $1-f_i$ for a requested true value and $f_i$ for a requested false value.

The indicator at a triple address $y$ is the product over coordinates $i$ and $z\in H\setminus\{y_i\}$ of $(Y_i-z)/(y_i-z)$. Sum these products over the diagonal or the indicated clauses. Each check is performed at all $Z\in T$. The difference has degree at most $4w_0<p$ by [PointChecks](../lean/PointChecks.lean), so the tests enforce a polynomial identity. The four measurements are the three values and the right side. They are linear functions of the label. The diagonal indicator is fixed. For a fixed tag, the clause check has the form

$$
 \sum_{i,j,k} W_{ijk} X_{ijk,\alpha\beta\gamma}=z \quad\text{in }T .
$$

In fact the product of three false-literal factors is a known scalar. Multiply each address weight by that scalar, even when it is zero. To generate the weights, evaluate the product directly with at most $3b^2$ factors per triple. Neither a dense expansion in $3b$ variables nor an enumeration of all formulas is needed. Fixed truth values can use zero weights and target zero or one. The fixed-layout proof keeps the resulting test symbolic. See [ClauseQueries](../lean/ClauseQueries.lean) and [CommonTests](../lean/CommonTests.lean). For the uniform program, [UBook](../lean/uniform-lean/UBook.lean) reads the bits, [UWeight](../lean/uniform-lean/UWeight.lean) and [UExpr](../lean/uniform-lean/UExpr.lean) compute the tests, and [UEntry](../lean/uniform-lean/UEntry.lean) assembles the stage.

**Other conditions.** On a line in a direction outside block $i$, require that $f_i$ have the same value at all $p$ substitutions for that direction. Compare the univariate coefficients. The padding and line-flatness equations define a linear subspace. One could reduce each system to at most $R$ rows by elimination. The uniform program [UFlat](../lean/uniform-lean/UFlat.lean) directly requires the forbidden coefficients to vanish and uses zero rows elsewhere. There is no additional condition on a plane. Pad the point and line tests so that there are $J=R+11p$ local tests per site. A satisfying assignment, its interpolating polynomials and their quotient witnesses appear only in the completeness proof. The algorithm does not construct them.

**Changing the alphabet.** Inject $T$ into $Q$ by canonical residues. This need not preserve addition. Store the $R$ input coordinates, and for every scalar comparison output or tag measurement store the $R+1$ successive partial sums in $T$ of the defining linear form, starting with zero. Encode each stored scalar by the injection. In detail, let

$$
 U=A(B+1)(w_0+(B+1)h),\quad
 M=(2p+1)U+4J,\quad D=R+(R+1)M.
$$

The register vector belongs to $Q^D$. Check that each input is in the image, each first sum is zero and each next sum is the encoded update from the previous sum and one input. Each gate reads at most three coordinates. Outside the injection image any fixed decoding works. The [uniform decoder](../lean/uniform-lean/UEntry.lean) reduces the index modulo $p$. The input and update tests exclude every such value from a valid record. The terminal tests read four final sums. For a comparison, [Frame.send](../lean/uniform-lean/UFrame.lean) repeats the selected $k$th final sum across all comparison slots with that same $k$ and zeros the other slots. [RunningSums](../lean/RunningSums.lean) verifies the encoded sums. [USeedFrame](../lean/uniform-lean/USeedFrame.lean) proves the transfer for the uniform construction and [TemplateRecode](../lean/TemplateRecode.lean) handles the fixed-layout version. [ProgramBounds](../lean/ProgramBounds.lean) gives $D\le L$ and the local count bound. Computing the matrices, even by dense elimination, is polynomial. At this point $q^D$ may be too large to enumerate.

### C. One round of shortening

For the parameters of part A, [URule](../lean/uniform-lean/URule.lean) defines the new stage. [CommonRound](../lean/CommonRound.lean) gives the version shared by every formula of this size. At entry, comparisons are between outputs of two $D$ by $D$ maps over $Q$. Each predicate reads four linear measurements. A fixed formula allows a Boolean table on $Q^4$. For a common layout, return the modular test of part B instead. All coordinates, bases, reindexings and tie breaks can be chosen lexicographically. Use first available pivots in elimination.

**Factor a comparison.** Apply Proposition 3 of the [paper](paper.md#5-an-optimal-sequence-of-rank-one-updates) to each output map $A_0$. The algorithm visits the coordinate vectors in order. Its state is a linear map $T_0$. A changed column gives $T'_0=(I+(A_0x-T_0x)\otimes\ell)T_0$. Generate the form $\ell$ by projecting modulo the common outputs, selecting the first nonzero coordinate and normalizing it. Apply the correction in Proposition 3 if necessary. [USeparate](../lean/uniform-lean/USeparate.lean) defines these choices. [UFactorCan](../lean/uniform-lean/UFactorCan.lean) shows that the program can realize them. The number of nonzero displacements is $\operatorname{rank}(I-A_0)$, while [URule](../lean/uniform-lean/URule.lean) reserves exactly $D$ slots.

**Build the comparison graph.** Keep one node for each old site and a copy for each predicate, linked to its original. For each end of each comparison, make states $0,\ldots,D$ and an auxiliary node before each update. Link state zero to the original, each auxiliary node to its pre-update state by equality and to the next state by that update. Link the two terminal states by equality. Give a predicate node its four measurements and its test. Give an auxiliary node four copies of the scalar $\ell(x)$ and read the first copy for the update. Give ordinary states and original nodes zero tags. All nodes other than predicate copies have the constant true test. Direct links as in [UpdatePlan](../lean/UpdatePlan.lean), with the target always having zero tag. Each link then acts as $x\mapsto x+\Delta\,g(x)$ for a known linear $\Delta$ and source tag $g$.

**Short observations.** Identify $Q^D$ with coefficient vectors of polynomials of degree $<D$. For each $z\in Q$, successively apply $f\mapsto(X-z)f'-k f$ for $k=D-1,\ldots,D-t$. This yields a surjective map $S_z$ into $Q^{d+t}$ by [TrimMap](../lean/TrimMap.lean). At each node create one site per $z$, with label $(v,y)$ of width $d+t+4$ intended as $(S_zx,g(x))$. Generate three kinds of checks.

* For padding, choose a linear right inverse $R_z$ of $S_z$. Test $y-gR_zv\in g(\ker S_z)$. This uses only four measurements and elimination. Also test the old guard on $y$.
* For a link compare $(v+S_z\Delta y,0)$ with the target label at $z$.
* For each ordered pair of observations at one node let $f,g'$ denote the two full maps including tags. Compute a linear section $R$ of $g'$ on its image, extended to the whole space. Compute a projection $P_0$ with kernel $f(\ker g')$. Compare $P_0$ of the first label with $P_0 f R$ of the second. For labels in their respective images this equality holds precisely when the labels have a common preimage. [LinearOverlap](../lean/LinearOverlap.lean) proves that this implementation also decodes to the cosets used by the soundness argument.

All three operations use matrices of polynomial dimension. In particular a choice of representative or a set of long labels in a proof is never a list the algorithm must generate. Query tables are copied or constructed from four-coordinate lookups. [Network](../lean/Network.lean) records the new checks. If the old count of sites, predicates and comparisons is $S$, the new count is at most $20q^2(L+1)S$. The product bound of part A applies to every intermediate count because the same upper bound on the growth factor is at least one. Materialize each new program once. Expanding a recursive expression tree of all its old maps is unnecessary.

### D. The resulting code

In the fixed-layout argument the starting width is at least $p>b\ge(a+8)c$, so at least one round runs. At a final site the two predicates are a fixed padding test and a test on the four stored tag coordinates. For each of the $n=\tau q^{D_{\rm final}}$ entries evaluate the former and look up the latter. Replace a failed padding test by a constant false modular test. Thus exactly one modular equality suffices per entry. See [`last_guard`](../lean/CommonRound.lean) in the fixed-layout construction.

At this point enumerate **all final labels**. For each comparison and each possible output label, equate the sums of the table entries in its two fibers. Construct the rows by addition on one side and subtraction on the other, including when the two tables coincide. Let $C_0$ be the kernel over $F$ of these fixed rows. There are at most $p^{5b}q^{D_{\rm final}}\le P^2$ such equations. A failed modular test forces the corresponding coordinate to zero. The resulting subcode $C_X$ is exactly the masked code. No switch enters the fixed rows.

For the uniform proof, [UParity](../lean/uniform-lean/UParity.lean) identifies the code with the kernel of the printed checks. [UCheckTable](../lean/uniform-lean/UCheckTable.lean) proves these entries are computable. [UFinish](../lean/uniform-lean/UFinish.lean) derives the following gap with $\eta=\epsilon$. [OneSpace](../lean/OneSpace.lean) gives the analogous conclusion for the shared layout with the choices in [GapSlack](../lean/GapSlack.lean).

$$
 \begin{aligned}
 \mathrm{SAT}&\ \Longrightarrow\ \exists v\in C_X,\quad 0<\mathrm{wt}(v)\le\tau,\\
 \mathrm{UNSAT}&\ \Longrightarrow\ \forall 0\ne v\in C_X,\quad
                    \mathrm{wt}(v)>\tau n^{1-\eta/2}.
 \end{aligned}
$$

The forward proof uses one occupied entry per table. The backward proof recovers an assignment from any nonzero word of weight at most the capacity. It handles cancellation in the sums above. In particular the procedure for generating the rows does not run the backward recovery algorithm.

For the uniform program the strict NO inequality suffices even with equality in the exponent estimate in Section 3. The program constructs the first stage in [USeed](../lean/uniform-lean/USeed.lean), advances the layout in [UAdvance](../lean/uniform-lean/UAdvance.lean), iterates in `URun` and emits a parity-check matrix in [UFinish](../lean/uniform-lean/UFinish.lean). The guard truth values can be computed before the final elimination.

### E. Why a short nonzero word decodes

Here are several details of the soundness proof. A list at a site is the support of its table with the associated nonzero coefficients. A discrepancy between two measurements counts positions at which the two pushed tables have unequal coefficients. The recovery lemmas track an upper bound on list size, a lower bound on the largest surviving list, and errors in comparisons and local tests. The lower bound matters because zero tables satisfy every homogeneous equation.

**1. Count single-label failures before averaging.** Let $Q$ be the field size, $p$ the characteristic, $S$ a set of polynomials of degrees below $D\le p$, and $h<p$ the number of ordinary derivatives including order zero. Choose an integer $\ell<p$ with

$$
|S|Q < (\ell+1)^{h+1}, \qquad R=(1+hD)\ell < Q.
$$

For jets of length $h$, the total numbers of lost distinct images and of labels involved in collisions, summed over evaluation points, are at most $|S|R$ and $2|S|R$. For a prime field, the integer part of $(|S|Q)^{1/(h+1)}$ gives the strict first inequality. Lean works directly with the inequalities, including the case of a perfect power.

Shift every derivative polynomial by $X^D$. This preserves all collisions and makes the shifted polynomials nonzero. In the interpolation box select a relation with minimum support. Some derivative exponent varies among its active monomials. Take the largest such coordinate $i$. If weighting each coefficient by its exponent at $i$ always gave another vanishing relation, subtracting a scalar multiple of the original would remove one monomial and leave another. The exponent bound prevents cancellation modulo the characteristic. Hence some label has a nonzero weighted polynomial. The first-order difference of the two substituted identities shows that every collision of this label is a root of that polynomial. The scaled product rule never divides by a coordinate value.

For a tuple of $m$ coefficients, choose such a label among the distinct first coefficients, then among the distinct second coefficients inside the chosen prefix, and continue. Every competitor first separates at one of these $m$ positions. A collision forces a jet collision there. The chosen leaf therefore has at most $mR$ bad points. Remove it and repeat. This is the prefix selection argument in [PrefixSelection](../lean/PrefixSelection.lean). It replaces the weighting of prefix subtrees in Hair and Sahai. No balance among their sizes is assumed.

**2. Use a polynomial projection for shortening.** In a space of degree below $j+1$, use

$$
P \longmapsto (X-a)P'-jP.
$$

Assume $0<t<d$ and $d+2t\le\operatorname{char} K$ as in [PolarTrim](../lean/PolarTrim.lean) and [PolarCounts](../lean/PolarCounts.lean). In the Taylor basis at $a$ the multiplier at index $i$ is $i-j$. Iterating $t$ times from dimension $d+t$ leaves a polynomial of degree below $d$. The kernel on that space consists of the multiples of $(X-a)^d$. At other points multiplicities drop by at most $t$. This proves the three-kernel direct-sum property and allows the jet estimate to be applied twice, on the distinct images at each stage. Extra additive measurements are retained as a common tag.

In Polar.Family.recover the full dimension bound is $d+2t$ with $d>t$. Repeated pair indices are allowed in the average and charged at most $M/Q$. The proof produces a table of support at most $M$ whose discrepancy at every index is at most $64(\mu M+e)$. Removing padding first changes pair errors to at most $3e$. Including the loss on the tested table gives $193(e+\mu M)$. Each recovered map costs at most $430(e+\mu M)$. For routes of length at most $L$, the common one-step multiplier $1000(L+1)$ covers the two chains, a predicate or a largest-list loss. These constants are upper bounds.

**3. Fit in a fixed coordinate order.** For this estimate $Q$ counts samples on each axis. In the initial system it equals $p=|T|$, and interpolation takes place over the rational function field $K=T(Z)$ on the distinct samples $(Z-x)^{h_{\rm depth}}$ for $x\in T$, with $h_{\rm depth}=6(ab+1)$. We use $h$ locally for the dimension. Let $E$ be the sum over directions of the fractions of grid points disagreeing with their prescribed lines. Write $z$ for the fraction of grid points where the fitted function disagrees with the input. See [AxisTensor](../lean/AxisTensor.lean). In dimension $h$ let $u=B+1$, $Q\ge128hu^2$, and $E\le1/(64hu)$. Set $\eta=1/(64hu)$, $\tau_0=\eta/h$, and $\theta=1/(32u)$. In a layer of dimension $j$ the permitted combined error is $(2h-j)\tau_0$. Passing to dimension $j-1$ adds $\tau_0$. Applying the averaging bound to the sum of the slice and crossing errors gives at least $u$ suitable slices. Interpolate their fits. The rough fit is within $1/2$, and the variance inequality

$$
z(1-z)\le 2E + hB/Q
$$

improves this to $z\le4E+2hB/Q$. The proof allows a different line prescription on every axis line. It only chooses the starting occurrence once.

**4. Recover identities off the sample grid.** The code extends the fitted tuple to functions on the whole field whose restrictions in each coordinate are polynomials of degree at most $B$. Each residual has individual degree at most $4B$. A nonzero value anywhere forces a sampled nonzero fraction at least $1-4hB/Q$. For a component that should be constant off its own block, fix a good sampled value of an outside coordinate by averaging. The difference from this fixed slice has small support on the sample grid and is therefore zero everywhere. The eleven equations then give Boolean values, equal copies and satisfaction of each signed clause at its own index triple.

### F. From local estimates to a global witness

After deleting invalid entries, a table with at most $N$ tests of error $e$ loses at most $(N+1)e$ in the tracked maximum-list guarantee, and comparisons have error at most $(2N+1)e$ by [CircuitClean](../lean/CircuitClean.lean). [WireMatching](../lean/WireMatching.lean) handles a wire that is injective only on allowed labels. [SliceBudget](../lean/SliceBudget.lean) and [SliceDigits](../lean/SliceDigits.lean) turn the jet collision bound for each parent list into averaged incidence failures. No union bound over all labels is needed.

[GridExchange](../lean/GridExchange.lean) proves the endpoint distribution identity by permuting coordinates between independent points. [BubbleOrder](../lean/BubbleOrder.lean), [Trails](../lean/Trails.lean) and [LastLine](../lean/LastLine.lean) put each desired direction last in turn. The prefix then gives a single prescription on a whole line with a defined fallback on failure. [GridIncidences](../lean/GridIncidences.lean) and [IncidenceBudget](../lean/IncidenceBudget.lean) verify the commuting comparisons, forward and reverse movements, and the average cost of each adjacent swap.

Write $j$ for dimension, $k$ for the guaranteed clean list size, $a_0$ for a bound per incidence, and $e_0\le a_0$ for cleaned comparison error. [PointSupply](../lean/PointSupply.lean) yields mean point mass at least $k-2a_0-j(a_0+e_0)$. A single step costs at most $2a_0$ on average. [PlaneSquare](../lean/PlaneSquare.lean) bounds a swap by $14a_0$. With at most $j$ swaps per direction, the sufficient inequality at $\delta=1/(64j(B+1))$ is

$$
 2ja_0 + j(2ja_0+14ja_0) < \delta\big(k-2a_0-j(a_0+e_0)\big).
$$

The compiled system has $j=3b$, $B=6b^2$. The generic estimates use the larger digit parameter $3b^2$ to cover both quantities. [USeed](../lean/uniform-lean/USeed.lean) uses this choice in the machine proof. The related [InitialDecode](../lean/InitialDecode.lean) and [TemplateOuter](../lean/TemplateOuter.lean) constructions also instantiate the local estimates. The resulting paths provide the line data for the fitting and decoding step in part E. This recovers one satisfying assignment.
