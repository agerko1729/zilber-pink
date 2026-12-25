# The arithmetic bound for Legendre powers

For a polynomial denominator estimate and finite strict intersections in every dimension see [powers of linear forms in modular coordinates](MODULAR-SECTIONS.md).

[Modular Mordell–Lang](MODULAR-ORBITS.md) · [Geometric results](GEOMETRIC.md) · [Types and axioms](../CheckBKU.lean)

Write $L=\mathbb C\setminus\{0,1\}$. On $L^k$ use the sum of the $k$ standard Legendre variations. At a point $x$, the orbit dimension is the number of distinct non-CM elliptic isogeny classes among its coordinates. On a member $W$, take the largest such number $a(W)$. In a fixed closed input, $W$ is source-optimal if every strictly larger irreducible member has strictly greater $a-\dim$.

Two slots **match** when their periods are related by a rational matrix of positive determinant. The [index](../ZilberPink/IsogenyHeightIndex.lean) is the least positive determinant of an integral matrix realizing the [correspondence on their classical $j$-values](../ZilberPink/CMHeckeValues.lean). Unmatched pairs have index zero. Fixed levels allow imprimitive matrices. These statements concern complex periods and impose no field of definition for an isogeny.

## One bounded pair would suffice

Fix $K\ge0$. [`finite_iff_residual_index`](../ZilberPink/ModularIndices/Criterion.lean) proves the equivalence of the following assertions.

1. For every $k\le K$, every complex Zariski-closed input in $L^k$ has finitely many source-optimal members of all dimensions.
2. For every $k\le K$ and every irreducible $\overline{\mathbb Q}$-defined input $Y\subseteq L^k$, there is a cutoff $N(Y)$ with the following property. Take an optimal point $x$ of $Y$ with all coordinates algebraic, at least three slots outside CM, and a matching partner in a distinct slot for every non-CM slot. **Some pair of distinct non-CM slots has positive index at most $N(Y)$.**

The pair can change with $x$. Two distinct slots can have the same parameter. The cutoff need not be effective. **Lean has no proof of assertion 2 in general.** Already in $L^3$ the test includes three mutually matched non-CM slots on arithmetic curves. [Papas](https://arxiv.org/abs/2611.39180) and [Jaswal](https://manvirjaswal.github.io/papers/zilber-pink-y13/) give preprints on curves in $Y(1)^3$. Here the [curve analysis](../ZilberPink/PlaneCurves/Remaining.lean) leaves cases unresolved. The equivalence concerns optimality in Legendre powers. It does not assert the BKU theorem for arbitrary variations.

## What is already finite

In each closed complex input, fix any finite list of prescribed Hecke classes. In each optimum count only slots that

- are constant, algebraic, non-CM and outside the prescribed classes, and
- match another distinct constant slot.

Both endpoints count. [`finite_optima_one_algebraic_relation`](../ZilberPink/ModularIndices/Relations.lean) proves that the optima with at most two such slots are finite in number. The prescribed representatives may be transcendental. On a regular pullback, test the closure of the image. With the same cutoff there are finitely many source or period optima in any closed input of the source.

## Polynomial bounds in the field degree

For a source optimum $Z$ in any closed complex input, select its constant CM slots and those constant algebraic slots matching a distinct constant slot. Let $d_Z$ be the joint degree over $\mathbb Q$ of the **Legendre parameters** of the selected slots. [Modular.lean](../ZilberPink/GlobalCounts/Modular.lean) proves finiteness in any dimension for each of the following families.

1. For fixed $A,e\in\mathbb N$, each ordered pair of selected slots beginning with a non-CM slot has index at most $A d_Z^e$. There is no Weil-height cutoff. The index test includes equal slots and gives unmatched pairs index zero.
2. For fixed $C\in\mathbb R$ and $e\in\mathbb N$, every selected non-CM slot has absolute logarithmic height of its $j$-invariant at most $C d_Z^e$. No height bound is imposed on CM, moving or unmatched slots.

The [global count](GLOBAL-COUNTS.md) allows **any natural exponent** in the second test. The [earlier height bound](../ZilberPink/ModularIndices/Heights.lean) used a small exponent depending on the number of selected slots. Neither test has been established for every optimum with common constants. The first tests all indicated pairs. The residual criterion above asks for one bounded pair.

## Sums of powers

Fix distinct nonnegative integers $e_i$ and any complex number $c$. On an irreducible input $Y$ of source defect at most two, suppose
$$
\sum_{i=1}^k j_i^{2^{e_i}}=c .
$$
Then [all source optima in $Y$ are finite in number](../ZilberPink/ModularIndices/Powers.lean). For a regular pullback satisfying this equation, if the generic orbit dimension on the image closure is at most three, both source and period optima are finite on **every** closed input. This rank bound holds automatically with at most three slots. At a domain level containing monodromy and for a proper period map, `maximal_atypical_power_sum` gives finiteness including the singular-image clause. An example of the equation is $j_1+j_2^2+j_3^4=c$.

A proper optimum has defect at most one. If it has a repeated algebraic non-CM constant, its moving projection has defect zero, all constant slots are algebraic, and all the non-CM constants are isogenous. By the bound on moving indices, the special projection belongs to a fixed finite list. Hence the sum over constant slots belongs to a finite list as well. No height is assigned to a transcendental $c$.

Let $D$ be the joint degree of these algebraic invariants and $H$ the largest logarithmic Weil height among their non-CM entries. CM heights are $O_\varepsilon(D^\varepsilon)$ for every $\varepsilon>0$. Isolate the largest **non-CM** exponent $q$. The exponents of the other non-CM terms sum to at most $q-1$. Comparing heights within the one isogeny class gives
$$
q H \le (q-1)H + O_\varepsilon\bigl(D^\varepsilon+\log(2+H)\bigr).
$$
Absorbing the logarithm gives $H=O_\varepsilon(D^\varepsilon)$. The invariant degree is at most the Legendre parameter degree. Thus the preceding finiteness test applies. Members without any repeated non-CM algebraic constant already satisfy it.

Compare [Habegger and Pila, §4](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=14) on asymmetric curves and [Pazuki, Theorem 1.1](https://arxiv.org/pdf/1611.01094#page=1) on isogeny height comparison. The bounds here need not be effective.

## Geometrically generic inputs

This is an unconditional non-density result in arbitrary dimension. Let $Y\subseteq L^k$ be irreducible of dimension $d$. Under either hypothesis below, **one proper Zariski-closed subset of $Y$ contains every $W\subseteq Y$ with $e(W)<e(Y)$**.

- Every coordinate projection whose closure is defined over $\overline{\mathbb Q}$ has source defect at most one.
- No projection to $d+2$ distinct coordinates has closure defined over $\overline{\mathbb Q}$.

The second hypothesis implies the first. If an arithmetic projection has codimension at least two, one can drop coordinates, or add independent ones so the projection closure is an entire cylinder, to reach exactly $d+2$ slots. To prove the first case, exclude the finitely many levels below the transcendental index bound that do not contain $Y$. Away from these levels, the frozen algebraic slots capture the entire orbit loss on each optimum. Density of a family with a common set of such slots forces an arithmetic projection of defect at least two, unless the family is already in the finite one-pair case.

The [affine statement](../ZilberPink/ModularIndices/Generic.lean), `geometrically_generic_invariants`, gives a formulation of [Aslanyan, Eterović and Fowler, Theorem 1.1](https://arxiv.org/pdf/2509.03160#page=1). Let $C$ be irreducible of dimension $d$ in the affine space of $k$ classical $j$-invariants. Suppose some tuple in $C$ has $k$ distinct non-CM isogeny classes and no projection of $C$ to $d+2$ distinct coordinates has Zariski closure defined over $\overline{\mathbb Q}$. Then the tuples in $C$ with **fewer than $k-d$ distinct non-CM classes** are not Zariski dense in $C$. The proof uses the surjective Legendre invariant map with finite fibers. This result gives no general bound for inputs defined over $\overline{\mathbb Q}$ in codimension at least two.

## An affine polynomial criterion

For $k\le K$ let $C\subseteq\mathbb C^k$ be irreducible and defined over $\overline{\mathbb Q}$. Require that $C$ contain a tuple with $k$ distinct non-CM isogeny classes. For $x\in C$ write $r(x)$ for the number of distinct isogeny classes among its non-CM entries.

Find **one polynomial per $C$** with algebraic coefficients that does not vanish identically on $C$ and vanishes on all algebraic $x\in C$ satisfying
$$
r(x)< k-\dim C.
$$
There is no uniform degree requirement. By [the affine criterion](../ZilberPink/ModularIndices/Generic.lean), existence for all such $C$ and all $k\le K$ is equivalent to finiteness of source optima on all complex Legendre inputs up to $K$ slots. The polynomial is **not constructed in general**.

To prove sufficiency, project an arbitrary arithmetic input to a full-rank tuple, preserving dimension. The point defect can only decrease under this projection, and the input defect stays the same. Pass to the invariants by a regular map with finite fibers. The polynomial then bounds the locus of algebraic points of strict defect drop inside a proper closed subset. Induction on the closure of algebraic optimal points gives the residual point assertion. Conversely, finiteness controls strict drops above $C$. A separating polynomial can be chosen over $\overline{\mathbb Q}$ because all the points where it must vanish are algebraic.

## How the index reduction works

1. Fix the set of constant slots. On a relative open set, each weak optimum meeting that open retains the generic orbit dimension of the input on the remaining slots. This holds also on their pairwise projections. A match of two moving slots holding throughout the member then holds throughout the input. A general point tests all closed levels at once. [Noetherian induction](../ZilberPink/ModularIndices/Bounds.lean) gives a common bound, including for regular pullbacks.
2. [Spread the input](../ZilberPink/ModularIndices/Envelopes.lean) over its coefficients. For each source optimum the spread has an optimum whose image closure is the arithmetic envelope of the original member. A match holding throughout the member holds at one common level there and extends at that level to the envelope. The minimum index can decrease at specializations. A transcendental specialization forces both matched coordinates to move on the envelope. The bound from step 1 therefore covers even **constant transcendental** matches on the original optimum. It gives no bound for matches occurring only at specializations of a positive-dimensional member.
3. Restrict to finitely many patterns of bounded levels. It now suffices to prove finiteness for optimal points on the projection to CM and repeated algebraic constant slots. The Zariski closure of a set of algebraic tuples and its irreducible components are defined over $\overline{\mathbb Q}$. Restricting the input preserves optimality of points that remain in it.
4. The one-pair result covers tuples with at most two non-CM slots. Otherwise assertion 2 supplies a pair at one of finitely many levels. On that level one slot can be omitted without changing the orbit dimension. Apply induction in smaller powers and lift through the regular projection. Necessity follows by taking a maximum over finitely many points.

## Context

For the modular geometry compare [Habegger and Pila, Proposition 6.6](https://arxiv.org/pdf/1409.0771#page=21) and [Pila and Tsimerman, Theorem 7.1](https://arxiv.org/pdf/1412.8255#page=11). For reductions involving field extensions and optimality see [Barroero and Dill](https://arxiv.org/abs/2103.07422). The index criterion above is stated in the specific Legendre model. The proof uses the [period graph](PERIOD-GRAPHS.md) and [arithmetic estimates](MODULAR-ORBITS.md) in this library.

The [OpenAI mixed Shimura formalization](https://math.mit.edu/~drew/zilber-pink/) and the [Alpöge–Anonymous–Claude Shimura formalization](https://math.mit.edu/~drew/alpoge-anon-claude/projects/15-zilber-pink/index.html) have different formal statements and hypotheses. See also [Goel](https://hexagonmath.org/2612.01194v1) for an explicit modular specialization of announced Shimura results. This library has no formal translation of those results to the index criterion. The word “open” here refers to what is missing from this Lean proof.
