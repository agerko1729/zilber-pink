# Reducing the conjecture to isolated points

[Proofs by topic](README.md) · [Exact statement and open problems](../THEOREM.md) · [Local isolation](PERIOD-GRAPHS.md#what-this-gives-for-exceptional-points) · [Global counts](GLOBAL-COUNTS.md)

**The point estimate is open.** Lean proves that it is equivalent to the [proper-map conjecture](../ZilberPink/BKUStatement.lean). For a fixed variation it also constructs finitely many sections that detect special and optimal subvarieties. These reductions do not give an upper bound independent of the exceptional point.

## The isolated point estimate

Take a smooth complex base $B$, a finite set $H$ of [neat irreducible moving factors](../ZilberPink/OrbitLoss/Factors.lean) of weight zero, and its sum $V$. Use the same fiber marking for the factor conditions. Let $a(Y)$ denote the generic Hodge orbit dimension on an irreducible closed input $Y$, $p(Y)$ its period dimension, and $e(Y)=a(Y)-\dim Y$ its source defect. Require that the generic orbit dimensions on $B$ add for every subset of $H$. Test only $Y$ with

$$
d=\dim Y=p(Y)>0,\qquad a(Y)=a(B).
$$

These conditions are on the sum. The period dimension on $B$ may exceed $d$. Monodromy can shrink on restriction to $Y$.

An [isolated excessive loss](../ZilberPink/RelativeMaximalPoints.lean) is a point $x\in Y$ with $a(x)<a(Y)-d$ such that $e(Z)\ge e(Y)$ for every positive-dimensional irreducible $Z\subseteq Y$ through $x$. Isolation here means maximality among algebraic subvarieties with a defect drop. There is no assumption that a neighborhood of $x$ contains no other such points. The presence of even one such point forces $p(Y)=\dim Y$.

The [theorem](../ZilberPink/Isolation/Theorem.lean) uses **one positive bound per base, list and input**. At each of the isolated points specified below, choose two members of $H$, possibly equal. A [rational Lie subalgebra](FACTORS.md#a-uniform-bound-on-one-pair) in the endomorphisms of their sum must contain the point grading after complexification and have filtered rank strictly below the generic rank of that pair on $Y$. A single nonzero integer of absolute value at most the bound must clear all entries of its orthogonal projector. The integer, the pair and the algebra can vary with $x$. The algebra can be larger than the point Lie algebra.

In a second [equivalent test](ORDERS.md#the-missing-arithmetic-bound) one bounds the trace discriminant of the full Hodge endomorphism ring on the endomorphism lattice of one pair losing orbit dimension. This is an equivalence of **universal assertions**. It does not convert an arbitrary certificate of strict loss at one point into an upper bound for its discriminant.

### Which lists and points to test

Write $n=|H|$. Use the adjoint levels on the ambient base.

- **Above level two.** Take one factor, or two of the same generic orbit dimension and adjoint level. Every proper subset must retain its full orbit dimension at $x$. Require also that no positive-dimensional subvariety of $Y$ through $x$ lose even one orbit dimension.
- **At levels one and two.** Every proper subset must lose at most $d$ orbit dimensions at $x$. Require $a(B)>d$. Write $c$ for the number of factors with ambient orbit dimension at least two. The [earlier size test](LEVELS.md#equivalent-point-tests) requires $n\le 2\lfloor(d+2)/2\rfloor$ or $n+c\le 2(d+1)$. If $b$ factors have level two, impose the additional [restriction](../ZilberPink/Isolation/Selection.lean)

$$
\begin{aligned}
b<n &\quad\Longrightarrow\quad n+3b\le 2d+2,\\
b=n &\quad\Longrightarrow\quad n=2\ \text{or}\ 2n\le d+2.
\end{aligned}
$$

For example, when $d=2$, a four-factor test can use only level-one factors. If every factor has level two, only one or two factors need testing. At the largest possible size $2(d+1)$, the loss on every subset is the number of intact pairs from one perfect matching.

The three universal tests using a pair bound, Zariski non-density, or finiteness of these point sets are [each equivalent](../ZilberPink/Isolation/Theorem.lean) to **BKU.Conjecture**. No properness or arithmetic hypothesis is imposed on the auxiliary point tests. The implication from the conjecture, which assumes properness, uses the earlier [reduction to proper embeddings](EMBEDDED.md).

### How isolation and the counts enter

Suppose the union of subvarieties with smaller defect is dense in an input. If the positive-dimensional members already have dense union, a [smaller slice](../ZilberPink/Isolation/Slices.lean) retains the generic orbit dimension and meets a dense set of members, losing at most one dimension in each intersection. Their relative defect still drops. [Induction](../ZilberPink/Isolation/Excess.lean) therefore leaves a dense set of isolated points on an input of unchanged orbit dimension. The same reasoning works for an absolute orbit-rank threshold.

Choose a minimal sublist retaining the required loss at each point. Some sublist works densely. In the low-level test, on a smooth piece either the sublist consists of two level-two factors or each level-two factor separately loses at least two dimensions. An unchanged level-two factor would need a pair contributing a strict extra loss. On a proper sublist, [horizontality](../ZilberPink/Isolation/Level.lean) precludes that contribution. Starting from the individual losses, at most two further factors are needed per additional unit of loss. This gives the displayed restrictions. Density supplies a smooth piece for this argument. The bound for a qualifying list still covers points on the singular part of $Y$.

## Two arithmetic estimates

[**Theorem**](../ZilberPink/Isolation/PairEstimates.lean) (`conjecture_iff_isolated_pair_arithmetic`). The proper-map conjecture is equivalent to the two assertions below for all the lists and inputs specified above, with three further restrictions. Write $T$ for the indicated high- or low-level set of isolated points.

- Test $Y$ only if some nonempty relative Zariski open has all its points of strict source defect drop in $T$.
- At the tested $x\in T$, for each $U\in H$, every irreducible closed subvariety of $B$ through $x$ of period dimension zero for $U$ must have codimension at least $p_U(Y)$ in $B$.
- Omit the [exceptional matches](../ZilberPink/Isolation/ExcludedPairs.lean). Here two factors, individually of full ambient orbit dimension at $x$, have nonadditive orbit dimension there. For some ordering $U,V$, one has $a_V(B)<a_{U\oplus V}(Y)$ and $h<\min(p_U(Y)+p_V(Y),a_U(x))$, where $h$ is the smaller of the two horizontal dimensions at $x$.

The last two restrictions hold on a nonempty relative open. In particular, above level two a two-factor test remains only if the sum of the two period dimensions on $Y$ is at most the smaller ambient horizontal dimension.

1. **Conjugation.** Write $b=e(Y)-a(x)>0$. Form the [remaining set of factors](../ZilberPink/Isolation/PairLinks.lean) at $x$ and call its sum $R$. After fixing a finite set of complex coefficients independent of $x$, require $a_R(\sigma x)-a_R(x)<b$ for all conjugates lying in $Y$. Test this only if $R$ lacks [domain invariance](CONJUGATION.md) and $a_R(Y)-a_R(x)\ge b$. Use the **same** $R$ at both points.
2. **Denominators.** Enlarge any prescribed finite coefficient set to a finite $S\subset\mathbb C$. For each tested point, use any nonzero projective chart and let $m$ be the joint degree of its coordinates over $\mathbb Q(S)$. When $m$ is finite, require [both denominator tests](PROJECTOR-HEIGHT.md#bounds-from-individual-factors-and-pairs) with $Z=\{x\}$ and $N=A(1+m)^k$. The same $S,A,k$ must work throughout this test set. The point may fail to be optimal for the smaller systems.

$R$ retains each individual loss relative to $B$. It also retains a maximal factor $U$ linked at $x$ by nonadditivity to some $V$ with $a_V(B)<a_{U\oplus V}(B)$, if $V$ loses orbit dimension or $p_U(Y)+p_V(Y)\le h$. In particular **$R$ can contain the entire list**. On an arithmetic base there is also an [algebraicity criterion](../ZilberPink/Isolation/AlgebraicMatches.lean) when the factors are individually maximal and the new links satisfy a horizontal inequality.

[Induction on input dimension and number of factors](../ZilberPink/Isolation/OpenInputs.lean) justifies the first restriction. [Transport](../ZilberPink/Isolation/Arithmetic.lean) bounds the gain on the whole list by the gain on $R$. Choose a common relative open $O$ for the three restrictions and work on $T\cap O$. Fix coefficients defining $Y$ and $Y\setminus O$ before applying the degree test. Conjugates stay in $O$ and retain their strict drop, so they belong to the countable set of optimal points. The coordinate orbit is then finite. The subpower count bounds its size uniformly, giving finiteness on $O$ and hence non-density in $Y$. Conversely, finiteness of $T$ supplies both assertions.

The earlier uniform estimate needs one witness at each point. This polynomial estimate applies to **every** losing factor and every dependent pair that loses orbit dimension. Both arithmetic assertions remain open in general.

### Residual estimates

[**conjecture_iff_residual_estimates**](../ZilberPink/Isolation/Residual.lean) narrows both open tests. Write $L_K=a_K(Y)-a_K(x)$ for the loss on the sum of a subset $K\subseteq H$. The margin is still the **whole** list’s excess $b=L_H-d$.

On one nonempty relative Zariski open of $Y$, [simultaneous bounds](../ZilberPink/MovingPeriods/SeparateFactors.lean) apply to all subsets. The [period depth](../ZilberPink/MovingPeriods/PeriodDepth.lean) $t_U=\min_{Z\supseteq Y}(\operatorname{codim}_B Z+p_U(Z))$ bounds from below the codimension of every period-zero subvariety for $U$ through $x$. Suppose

$$
L_I<\sum_{U\in I} t_U\qquad(\varnothing\ne I\subseteq K).
$$

Put each factor of $K$ on its own copy of $B$. Some special subvariety through the diagonal tuple has positive period in every factor. Its generic Hodge orbit and restricted monodromy orbit both have dimension $a_K(x)$. Fixing finitely many coefficients uniformly in $x,Y,K$ preserves the restricted monodromy orbit dimension under conjugation. The excess of Hodge orbit dimension over monodromy orbit dimension on the conjugate is at most the sum of the individual excesses. This bounds [the conjugate rank gain](../ZilberPink/Isolation/RetainedLoss.lean) on $K$ by

$$
\sum_{U\in K}\max(0,L_{\{U\}}-c_U),
\qquad c_U=1\ \text{at level at most one},\quad c_U=2\ \text{otherwise}.
$$

On a base stable over $\overline{\mathbb Q}$, the same bound holds for the [gain on the arithmetic envelope of the point](../ZilberPink/ModelConjugation/RetainedLoss.lean). If the bound is at most one, any source optimum for $K$ through $x$ in an arithmetic input is defined over $\overline{\mathbb Q}$.

Thus individual losses of at most one allow no rank increase under the strict inequalities. For $K=H$ these inequalities require $\sum t_U>d+b$. They cannot hold for a single factor on the whole base. For the low-level test they hold if every $p_U(Y)<p_U(B)$ and $b<|H|$.

[**ResidualEstimates**](../ZilberPink/Isolation/Residual.lean) asks for the following on the remaining points.

1. **Gain.** Test subsets of the factors in $R$. If a pair adds no rank over one partner at the conjugate, deleting the other factor cannot reduce the gain. [Moving quotients](../ZilberPink/MovingPeriods/MovingLinks.lean) furnish such equalities, as does domain invariance of both the pair and the partner when their point ranks agree. Unresolved subsets exclude both cases. Each maximal-rank factor must have a dependent partner in the subset. Lower bounds for loss retained at conjugates add on disjoint subsets. Test a point only if some unresolved $K$ has $L_K\ge b$ and every certified retained loss $k$ leaves $L_K-k\ge b$. At that point require gain $<b$ for **every** unresolved noninvariant subset with loss at least $b$, using one coefficient set across points and subsets.
2. **Denominators.** Keep the field-degree test for every losing factor and every losing dependent pair [uncovered in both orders](../ZilberPink/Isolation/UncoveredPairs.lean), even where no gain test is needed. A covered pair’s denominator is polynomially bounded in its partner’s. Under additivity, dependence of distinct factors lowers the pair’s rank increment over the partner. [Covered drops and the specified horizontal quotients](../ZilberPink/Isolation/CoveredDrops.lean) lie in a proper closed subset of $Y$ and are discarded before either test. On curves this subset is finite.

## Finitely many sections for a fixed variation

Here the variation $V$ is arbitrary. Call $W\subseteq Y$ relatively special if every strictly larger subvariety inside $Y$ has larger orbit dimension. On the whole smooth base this is ordinary specialness. For fixed $V,Y$, [**sections_exist**](../ZilberPink/Isolation/Sections.lean) gives a finite family of closed irreducible sections $T\subseteq Y$, each with $a(T)=a(Y)$ and $p(T)=\dim T$. It assigns distinct points $x_W\in W\cap T$ to **all** relatively special $W$. For the section used by $W$,

$$
\dim T=\dim Y-\dim W,\qquad
a(x_W)=a(W),\qquad e(x_W)-e(T)=e(W)-e(Y).
$$

The point has the same [intrinsic height](PROJECTOR-HEIGHT.md) as $W$. If $W$ is optimal for source defect in $Y$, the singleton is optimal in $T$. If $W$ is maximal with $e(W)<e(Y)$, the point is an isolated excessive loss there. For any orbit dimension threshold, the locus below it in $Y$ is Zariski closed if and only if each section has only finitely many singletons maximal among subvarieties below that threshold. The same family works for every threshold.

The construction uses countability of the relatively special subvarieties and simultaneous cuts avoiding smaller competitors. Every relatively special subvariety containing $x_W$ contains $W$. A section may be singular or defined over a transcendental field. For a singleton $W$, the section is $Y$ itself.

For a sum, [**bound_iff_marked**](../ZilberPink/Isolation/Denominators.lean) transfers the existence of a pair bound on the marked points back to the entire union of the associated subvarieties. Every component of the Zariski closure of the marks loses orbit dimension. Enlarge each component to a relatively special subvariety of equal orbit dimension. These finitely many enlargements cover every member marked there and furnish a new bound. Neither the original integer nor the original pair has to work on the union.

Consequently, closedness of the locus $a(x)<a(Y)$ in $Y$ is equivalent to a pair bound on isolated **strict** losses on each section. A point is isolated for this test if no positive-dimensional subvariety through it in the section has a strict loss. Section bounds on isolated **excessive** points imply a pair bound on the union of all $W\subseteq Y$ with $e(W)<e(Y)$. In the [high-level problem](LEVELS.md) algebraicity on all smooth bases in that class is [equivalent](../ZilberPink/Isolation/Level.lean) to finiteness of maximal strict special singletons on all such bases of full period dimension.

## Including the singularity test

Take a [level $\Gamma$](../ZilberPink/IntegralPresentation.lean) containing monodromy and preserving the domain. Assume that its intersection with the integral generic group has finite index in $\Gamma$ and that the period map $\Phi$ is proper. Use $B$ and the components of $\Phi^{-1}(\operatorname{Sing}\Phi(B))$ as inputs. The singular locus is that of the **whole** image. The [section theorem for maximal atypical members](../ZilberPink/Isolation/Atypical.lean) assigns them distinct optimal singletons. Each section retains the orbit dimension of its supplying input, possibly smaller than $a(B)$. Its dimension is at most $p(B)-p(W)$, with strict inequality for members qualifying only by the singularity test.

Suppose the optimal singletons on each selected section with $0<\dim T<p(B)$ are finite in number. Then **finite_iff_height** says that finiteness of the maximal atypical members is equivalent to bounded intrinsic height on just the numerical maximal atypical members with

$$
p(W)=0,\qquad \dim B-\dim W=p(B).
$$

This covers period fibers of excess dimension by the smaller sections. Both the smaller-section finiteness premise and the residual height bound remain unproved in general.

## Projections of maximal drops

Write $\delta=a-p$ for period defect. At a minimal isolated loss at levels one or two, every proper sublist with sum $U$ satisfies

$$
a_U(Y)-a_U(x)\le p_U(Y),\qquad \delta_U(Y)<\delta_V(Y).
$$

In particular the loss is bounded by the period dimension of **that projection**. This sharpens the test using $d$ alone. [**maximal_projection**](../ZilberPink/Isolation/Projections.lean) explains the improvement. If $V$ locally represents $U$, let $W$ be maximal in $Y$ with $e_V(W)<e_V(Y)$. Either $W$ remains maximal for $U$ and its codimension is at most $p_U(Y)-p_U(W)$, or neither defect for $U$ is smaller than at $Y$ anywhere in the interval $W\subseteq Z\subseteq Y$.

### Period dimension two

Suppose at every irreducible input the generic orbit dimension of $V$ agrees with that of a sum of systems of one weight. Split the sum into high and low adjoint levels at a threshold $k\ge 1$, and a summand of period dimension zero. Write $U$ for the sum of the low and stationary parts. Require full rationally simple infinitesimal monodromy for each high summand. Bound its period dimension by one, and impose the same bound on the **joint** period dimension of each pair of distinct high summands of equal level and ambient orbit dimension.

Suppose $p_V(B)=2$ and either $p_U(B)\le 1$ or $U$ has finitely many optima in every closed input. At a domain level containing monodromy with proper period map, [**ProfileBound.finite_flat_two**](../ZilberPink/Isolation/Projections.lean) proves finiteness of all maximal atypical members of period dimension zero, including those selected only by singularity. No height cutoff is used.

For members of source codimension two, maximality transfers to an optimality test on $U$. If $p_U(B)\le 1$, even their existence is ruled out. The members of lower codimension are contracted divisors, already finite. The argument gives no such general finiteness for positive-period members.

## Relation to earlier results

The [earlier point criterion](../ZilberPink/RelativePointFiniteness.lean) already tests maximal singleton drops. The [level separation](LEVELS.md) and the [divisor argument](SECTIONS.md) are other ingredients. The results here combine isolation with unchanged ambient orbit dimension, sharpen the factor counts and use finitely many sections in all codimensions.

The target is [Baldi, Klingler and Ullmo, Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=5). Their [Theorem 3.1](https://arxiv.org/pdf/2107.08838#page=6) gives a structure theorem for positive-period atypical subvarieties that allows families in product situations. For level see their [Theorem 3.3](https://arxiv.org/pdf/2107.08838#page=6) and [Conjecture 3.5](https://arxiv.org/pdf/2107.08838#page=7). The [statement guide](../THEOREM.md) gives the precise hypotheses used in Lean.
