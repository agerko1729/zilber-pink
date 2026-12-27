# Global counts and open arithmetic estimates

The [isolated point criterion](MOVING-POINTS.md) restricts the universal arithmetic tests below to whole bases without stationary summands or positive-dimensional source defect drops.

[Formal target](../THEOREM.md) · [Statements and axioms](../CheckBKU.lean) · [Earlier compact estimates](COMPACT-COUNTS.md)

## The global bound

Fix a smooth irreducible complex quasi-projective base in the coordinate model, a polarizable integral variation $V$ of one pure weight, and a Zariski-closed input $Y$. Let $a(W)$ and $p(W)$ denote the dimension of the generic Mumford–Tate orbit of the Hodge filtration and the period dimension on $W$. An irreducible closed $W\subseteq Y$ is **source-optimal** if $e(W)=a(W)-\dim W$ is strictly smaller than $e(T)$ for every irreducible closed $W\subsetneq T\subseteq Y$.

Let $D(W)$ be the [least positive denominator](../ZilberPink/RationalAdvanceMax.lean) of the polarization-orthogonal projector onto the full Mumford–Tate Lie algebra. Compute it on the integral endomorphism lattice at a point of maximal group dimension on $W$. The stationary part of the variation is retained.

For every $\varepsilon>0$ there is a $C>0$ such that for every real $H\ge1$ the bounded family is finite and

$$
\sum_{\substack{W\text{ source-optimal in }Y \\ D(W)\le H}} \deg W
\le C H^\varepsilon.
$$

The constant can depend on the base, $V$, $Y$ and $\varepsilon$. There is no compactness, simplicity, field of definition or properness condition. The input can be reducible. The [height comparisons](ORDERS.md) allow intrinsic tensor height or trace discriminant in place of the denominator.

[Weights.lean](../ZilberPink/GlobalCounts/Weights.lean) gives the degree sums in `LinearDegree`. [Theorem.lean](../ZilberPink/GlobalCounts/Theorem.lean) proves the cardinality estimates separately in `HorizontalDimension`.

| Sum of degrees | Cardinality | Members counted |
|---|---|---|
| Each has degree one | `subpower_points` | Source-optimal singletons of an irreducible input |
| `degree_optima` | `subpower_optima` | Source-optimal members of any closed input |
| `degree_period_optima` | `subpower_period_optima` | Members optimal for $a(W)-p(W)$ in any closed input |
| `degree_maximal_atypical` | `subpower_maximal_atypical` | Maximal members of the full BKU atypical family in the base |

The last result requires a proper period map at a [domain level](../ZilberPink/IntegralPresentation.lean) containing monodromy. The chosen group must preserve the domain and have a finite-index subgroup inside the integral generic group. The result includes period dimension zero and the singular-image clause.

**The count does not prove finiteness without a cutoff.** Even logarithmic growth satisfies the displayed bound. No effective constants are given.

### Counting with a single tensor line

The same degree bound holds with a larger family at each cutoff. In [`degree_separation`](../ZilberPink/GlobalCounts/Weights.lean), replace $D(W)$ by the least positive denominator of **any** [separating projector](../ZilberPink/GlobalCounts/Members.lean). At one point of maximal group dimension on $W$, choose a rational Lie subalgebra of the endomorphisms containing the circle grading. If its image modulo the flag stabilizer has dimension $s$, require

$$
s < e(T)+\dim W \qquad (W\subsetneq T\subseteq Y).
$$

Use the polarization-orthogonal projector onto that Lie algebra. The condition implies source optimality. The member's own Lie algebra always works at an optimum. The least cost is therefore at most $D(W)$.

For a [tensor version](../ZilberPink/GlobalCounts/TensorCount.lean), fix a reference fiber and transport the filtration at the chosen point there. Take a nonzero integral vector $v$ in a [tensor representation](../ZilberPink/Detector.lean) with both format indices $m,k\le b$. Require that the Hodge torus stabilize its **line**, and that the polarization self-pairing be at most $H^2$ for a positive integer $H$. Intersect the Lie algebra of the line stabilizer with the ambient generic Mumford–Tate Lie algebra. If the resulting rank modulo the flag stabilizer satisfies the displayed inequality, a separating projector has denominator at most $A H^j$ with $A,j$ independent of the member. The theorem also allows any fixed rational Lie subalgebra containing the transported grading in place of the ambient algebra.

Write $\delta(W)=a(W)-p(W)$. For a special $W$ maximal among those with $\delta(W)<\delta(B)$, it suffices to require $s<\delta(B)+p(W)$. This numerical count needs no properness or level hypothesis.

**Both clauses of atypicality.** At a domain level containing monodromy, use the generic Lie algebra as ambient algebra. Let $S$ be the preimage of the singular locus of the period image. Among the maximal BKU members, `shortAtypical` selects those passing the numerical test above or those contained in $S$ with a line satisfying

$$
s< e(T)+\dim W\qquad\text{for every irreducible closed }W\subsetneq T\subseteq S.
$$

For each $b$ and $\varepsilon>0$, `degree_short_atypical` bounds their degree sum by $O(H^\varepsilon)$, counting each member once. For a **proper** period map, `exists_shortAtypical` gives one $b$ for which every maximal BKU member qualifies at some $H$. Indeed, a member maximal by singularity alone is source-optimal in $S$, and an exact-rank witness works in either test. Only the bound on format indices is common. The length can vary with $W$.

Why can the rank exceed $a(W)$? The point Lie algebra [adds no directions modulo the flag stabilizer](../ZilberPink/GlobalCounts/Gap.lean) to the chosen Lie algebra. This gives the required dimension inequality for the period graph. Transport through the rational normalizer extends the certificate at one generic mark to every point of $W$. On a complementary section the displayed inequality is exactly the strict separation needed for the count. When $s=a(W)$, `denominator_of_short_exact` bounds $D(W)$ itself by a polynomial in $H$. This applies, in particular, to a line passing the numerical test with $\delta(B)-\delta(W)=1$. For larger $s$ the estimate is on the separating projector.

### Selected conjugates

[**`finite_shortConjugates`**](../ZilberPink/GlobalCounts/ConjugateLines.lean) fixes the input, a finite set $S$ of complex coefficients, $b$ and polynomial constants. Select any nonempty finite set $E$ of distinct conjugates of a member under automorphisms fixing $S$ and acting on the coordinate base. Each selected conjugate must lie in the input and have a separating line of length at most

$$
(1+A)\left(1+\sum_{Z\in E}\deg Z\right)^k.
$$

On an infinite orbit the member being counted must belong to $E$. On a finite orbit it can be any member. **Only finitely many members qualify.** Indeed the sum of degrees on $E$ is then bounded by a constant times its square root. The resulting uniform cutoff puts all the selected sets in one finite family. Taking the union of the finite orbits represented there still gives a finite set.

On the [isolated moving bases](MOVING-POINTS.md), `BKU.conjecture_iff_short_orbits` asks for such a set for **each** point $x$ with $a(x)<e(B)$. Use $|E|$ for the sum and require $s<e(B)$ at the selected points. The absence of larger defect drops ensures separation. Converse necessity follows by choosing singleton sets in a finite family. This **open estimate** makes no demand on the rank or the tensor length of the other conjugates.

### What degree means here

Use geometric degree in the given projective embedding. Intersect $W$ with $\dim W$ homogeneous hyperplanes and count the distinct complex points. [Degree.lean](../ZilberPink/GlobalCounts/Degree.lean) proves that the intersection is finite with a constant positive cardinality off the zero set of one nonzero polynomial in the hyperplane coefficients. This value is unique and unchanged on deleting a proper closed subset. A point has geometric degree one, whatever the degree of its field of definition.

For the classical interpretation on the reduced projective closure see [Schreyer, Lecture 23](https://www.math.uni-sb.de/ag/schreyer/images/PDFs/teaching/ss21_perugia/AlgGeomSlides23.pdf#page=6). The Lean definition uses generic section cardinality directly. No identification with a Hilbert polynomial, scheme length or degree for a different ample line bundle is formalized here.

## Two open arithmetic tests

[Criterion.lean](../ZilberPink/GlobalCounts/Criterion.lean) proves the following equivalence for fixed $V$. All closed inputs have finitely many source-optimal members if and only if **both** tests hold on every irreducible closed $Y$ with $p(Y)=\dim Y>0$.

1. **Transport of strict defect drop.** There is a finite set of complex coefficients such that, for any field automorphism fixing them and acting on the base in projective coordinates, the conjugate $y$ of any optimal point of $Y$ satisfies $e(\{y\})<e(Y)$ whenever $y\in Y$. One can also fix the coefficients of equations for the base and $Y$.
2. **Polynomial denominator bound.** For each finitely generated field $K\subseteq\mathbb C$ there are $A,k\in\mathbb N$ such that each optimal point $x$ of $Y$ with coordinates algebraic over $K$ satisfies $D(\{x\})\le A(1+[K(x):K])^k$. Use the joint degree of the normalized coordinates in a projective chart containing $x$. Only **finite** degrees are tested.

The [sharper test](CONJUGATION.md#what-remains) restricts both questions to inputs on which the moving orbit has dimension strictly larger than the source. The first test holds for [several classes](CONJUGATION.md#full-hodge-orbit-dimension), including regular pullbacks of filling systems and sums with stationary factors. The [orbit criterion](CONJUGATION.md#arithmetic-and-geometric-degree-together) allows geometric degree in the bound for higher-dimensional members.

In `BKU.conjecture_iff_conjugate_degree` it suffices to quantify over the [individual weight-zero variations specified here](../ZilberPink/AffinePowerBound.lean) on complements of polynomial hypersurfaces in affine space. The algebraic monodromy Lie algebra equals the generic Mumford–Tate Lie algebra and has dimension equal to the lattice rank $r\ge4$. There is no simplicity or irreducibility test on the variation. Require $0<\dim B=p(B)<a(B)$. The polynomial and $Y$ can have arbitrary complex coefficients. **Neither test has been proved for all such systems.** The equivalence does not verify the trace comparison, filtered descent or construction on the total space in the manuscript.

### Why the tests suffice

Induct on $Y$. Complementary sections of smaller dimension assign distinct optimal points to its proper positive-dimensional optima. Hence only finitely many of these larger competitors occur. Their union is closed and contains only finitely many points optimal in $Y$, by induction. Outside the union, a point of strict defect drop is automatically optimal. Indeed it lies in an optimum of no larger defect, which can be neither $Y$ nor a larger competitor.

Enlarge the field of the first test to fix this union, the base and $Y$. Outside the union every conjugate is now optimal. Optimal points form a countable set, so the orbit of the coordinate tuple is countable. Over this finitely generated field a [countable orbit is finite](../ZilberPink/GlobalCounts/Galois.lean), of size the joint degree $d$. Every conjugate has degree $d$. The second test bounds all their denominators by $A(1+d)^k$. The global count, with a sufficiently small exponent, gives $d=O(\sqrt d)$, hence bounded degree, bounded denominator and finiteness. For the converse, stabilize the finite set of optimal points by fixing coefficients of its equations and use the largest denominator on the set, or zero for the empty set.

## Applications

- For a sum of integral elliptic variations on a complex base, [optimal points](../ZilberPink/GlobalCounts/Elliptic.lean) of a fixed closed input with absolute logarithmic projective height at most $C[\mathbb Q(x):\mathbb Q]^k$ form a finite set for any fixed $C$ and natural $k$. This condition concerns algebraic projective coordinates.
- In a Legendre power, the [index and height bounds](MODULAR-INDICES.md#polynomial-bounds-in-the-field-degree) concern only certain constant coordinates of the member. The other coordinates can move or have transcendental values.

## How the global count works

The [compact-set theorem](COMPACT-COUNTS.md) alone leaves open what happens as points approach the boundary. Taking an increasing sequence of compact sets would lose control of the constants.

1. **Approach to the boundary.** Normalize by a largest homogeneous coordinate. Along an ultrafilter of samples, these bounded coordinates have a limit, possibly outside the base. [Immersion.lean](../ZilberPink/GlobalCounts/Immersion.lean) chooses a parametrization of minimal dimension admitting lifts along the filter. A nonzero analytic germ vanishing along the lifts would give a smaller source after resolution. A family of positive-dimensional fibers would likewise give lifts on a [common slice](../ZilberPink/GlobalCounts/Slices.lean). Local maximality of the derivative rank and isolation in the fiber give an injective derivative at the samples. This construction needs no immersion at the limit.
2. **Several punctures.** Pull the variation back to a punctured polydisk. Pass to a finite power cover and untwist the filtration by the local monodromy logarithms. [Projectors.lean](../ZilberPink/GlobalCounts/Projectors.lean) bounds the rational data polynomially in the denominator. [Germ.lean](../ZilberPink/GlobalCounts/Germ.lean) verifies the dimension condition on analytic sheets using the [period-graph inequality](PERIOD-GRAPHS.md), immersion and optimality. Free logarithmic offsets and the projector must be counted together in this dimension comparison.
3. **Counting with logarithms.** [Counting.lean](../ZilberPink/GlobalCounts/Counting.lean) counts distinct observed values with a common parameter and rational witnesses. Compare the log moduli modulo functions of the parameter and errors of order $\log H$. An integral dependence gives [logarithmically many strips](../ZilberPink/GlobalCounts/Strips.lean), each with one fewer independent logarithm. In the independent case, [weighted Taylor series](../ZilberPink/GlobalCounts/WeightedTaylor.lean), [Weierstrass elimination](../ZilberPink/GlobalCounts/Elimination.lean) and [interpolation](../ZilberPink/GlobalCounts/Interpolation.lean) either force stationarity of the observed values or lower the algebraic dimension of the witness set. The exponent is uniform in the power used to rescale the height. This gives the [local subpower bound](../ZilberPink/GlobalCounts/Chart.lean).
4. **From local samples to all members.** Each ultrafilter concentrates on a set satisfying such a bound. Finitely many of those sets cover all the optimal points. [Complementary sections](ISOLATION.md#how-isolation-and-the-counts-enter) assign distinct optimal points to all the optimal members, preserving the full denominator. For the atypical family also use the closed preimage of the singular locus.
5. **Sum of degrees.** For each member, constructibility of the test for at least $l$ distinct intersection points gives generic constancy for each fixed $l$. [Simultaneous hyperplane cuts](../ZilberPink/GlobalCounts/Hyperplanes.lean) avoid countably many exceptional polynomials. A complementary section with finite cardinality $d$ then makes the tests for $d$ and $d+1$ determine the degree on a nonempty open set. For each dimension of member, choose one section working for the entire countable family of relative special subvarieties of an irreducible input. Arrange also that the cut misses intersections of a member with any relative or ambient special subvariety that does not contain it. For a source optimum, **every** resulting intersection point is optimal on a component of the cut and has the same denominator as the member. Counting the distinct optimal points on the finitely many components of the sections gives the degree sum. The simultaneous choice can depend on the dimension and input. It is independent of $H$.

## Relation to previous work

- [Urbanik, Definition 1.9 and Theorem 1.10](https://arxiv.org/pdf/2512.04491#page=4) proves a global estimate for isolated period-zero atypical members when the generic adjoint group is rationally simple. Here [Urbanik’s definition of isolated](https://arxiv.org/pdf/2512.04491#page=3) requires maximality among **all** proper special subvarieties. He uses special Mumford–Tate groups and source codimension. The BKU test in this library uses period-image codimensions and a singularity clause. Urbanik bounds a **sum of projective degrees** using tensor order and polarization pairing. The tensor can define an atypical subdomain larger than the member’s generic domain. The Lean tensor count uses a **line** in an augmented tensor representation and a filtered rank threshold. Urbanik uses a **vector** stabilizer and source codimension. The project does not prove that one theorem specializes to the other.
- For counting distinct projections and combining upper bounds with large Galois orbits, see [Habegger–Pila, Theorem 1.2 and Corollary 7.2](https://arxiv.org/pdf/1409.0771). For analytic interpolation and Weierstrass decomposition, see [Binyamini–Novikov](https://arxiv.org/pdf/1605.04537).
- For the broader Hodge-theoretic setting see [Bakker–Klingler–Tsimerman on definability](https://arxiv.org/abs/1810.04801) and [Bakker–Tsimerman on Ax–Schanuel](https://benjamin-bakker.github.io/hodge.ax.schanuel.pdf). For a different use of discriminant and counting bounds for Hecke translates in the Siegel setting see [Baldi–Binyamini–Daw–Urbanik, §1.3](https://arxiv.org/pdf/2612.07478#page=5).

These comparisons make no priority claim. The Lean statements and their dependencies can be inspected independently of these papers.
