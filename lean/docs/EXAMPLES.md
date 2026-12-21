# Worked examples with elliptic periods

Lean proves the fixed-level finite-union claim in several families of nonconstant integral variations. The most informative family has a one-dimensional period image in a two-dimensional domain and a numerical atypical locus consisting of a single point. The result holds for **every transcendental slope**. For [every complex slope $c\ne0,\pm1$](../ZilberPink/AndreDilation.lean), including $1/2$, the numerical locus is finite and contains the center.

All the examples below use the analytic Legendre period ratio. Lean constructs the lattice, filtration, polarization and local changes of marking from the integral itself. It does not identify the resulting local system with the geometric first cohomology of a family of elliptic curves.

| System | Period dimension | Generic domain dimension | Conclusion in Lean |
| --- | --- | --- | --- |
| One copy, parameter $t$ | 1 | 1 | [Finite union](../ZilberPink/LegendrePair.lean) |
| Two copies, parameters $t,t-1$ | 1 | 2 | [Empty numerical locus](../ZilberPink/CMShiftExactLocus.lean). [Finite union](../ZilberPink/LegendreShiftPair.lean) for the combined family. |
| Two copies, $t,(2t-1)/(t+1)$ | 1 | 2 | [Finite union](../ZilberPink/LegendreReciprocalCombined.lean). The numerical locus consists of [exactly the two roots](../ZilberPink/CMExplicitLocus.lean) of $t^2-t+1$. |
| Two copies, $t,1/2+c(t-1/2)$ for $c$ outside a countable set of algebraic numbers | 1 | 2 | [Finite union at every arithmetic level](../ZilberPink/LegendreAnalyticExample.lean). The numerical locus is $\{1/2\}$. |
| Same pair with $c=1/2$ | 1 | 2 | [Arithmetic example](../ZilberPink/TransvectionWitness.lean) with an atypical point. [Finite](../ZilberPink/AndreDilation.lean). |

For the third row, [`Legendre.Dilation.exists_integral`](../ZilberPink/LegendreSheafExample.lean) asserts existence of a rank-four weight-one integral sheaf with these dimensions. It also proves that there are valid arithmetic levels. [`analytic_finite`](../ZilberPink/LegendreAnalyticExample.lean) uses the [analytic sheaf on the period closure](SHEAVES.md#functions-on-period-closures).

In particular, take **any integer $m\ge 2$**, for example $m=10$. The [Liouville example](../ZilberPink/LegendreLiouville.lean) uses Mathlib’s convergent series $c=\sum_{n\ge 0}m^{-n!}$. It asserts the dimensions, the exact numerical locus, existence of arithmetic levels and the full conclusion at every arithmetic level for the integral sheaf.

## The marked period

Use the **parameter** $z=k^2$, where $k$ is the conventional modulus. For the classical integrals and differential equations see [NIST DLMF §19.2](https://dlmf.nist.gov/19.2), [§19.4](https://dlmf.nist.gov/19.4) and [§19.5](https://dlmf.nist.gov/19.5). For the elliptic modular functions see [§23.15](https://dlmf.nist.gov/23.15). For the related finiteness theorem on products of modular curves see [Pila, *O-minimality and the André–Oort conjecture for $\mathbb C^n$*](https://annals.math.princeton.edu/2011/173-3/p11), generalizing André’s result for two factors. The modular interpretation and that theorem are external to the Lean proofs here.

For $z$ off both real cuts the ratio is $\tau(z)=iK(1-z)/K(z)$. Lean proves [positivity of its imaginary part](../ZilberPink/LegendreRatio.lean) and that [its derivative never vanishes](../ZilberPink/LegendreLocalRank.lean). Put $S(z)=1-z$ and $T(z)=z/(z-1)$. The difference $\tau(T(z))-\tau(z)$ is constant on each open half-plane. The two constants have opposite signs. The order-three relation for $S\circ T$ and nonconstancy of $\tau$ imply that the constants are [units in $\mathbb Z$](../ZilberPink/LegendreInteger.lean). Their ordering is unnecessary here.

The three parameters $z,T(z),T(S(z))$ give [integral triangular and inversion matrices](../ZilberPink/LegendreTransition.lean) for the atlas. For $t,t-1$, [crossing paths](../ZilberPink/LegendreCrossing.lean) starting at $1+i$ cross the real axis only at the prescribed value and end at $1-i$. Returning along a different crossing gives [two independent transvections](../ZilberPink/LegendreLoops.lean). The general argument below works for arbitrary distinct branch sets.

### The elliptic integral and its variation

In `ZilberPink.Legendre`, `analytic_K`, `ode_K` and `K_deriv_pos` concern the actual integral of the reciprocal principal square root of $1-z\sin^2 t$ from $0$ to $\pi/2$. Differentiation under the integral is justified locally on the slit plane by compact interval bounds. The Legendre differential operator on the integrand is the derivative in $t$ of $-\sin t\cos t/(4(1-z\sin^2 t)^{3/2})$, whose two endpoint values vanish.

`Coordinates.UpperCharts.variation` constructs a polarized integral weight-one variation from holomorphic upper half-plane charts and locally constant integral Möbius transitions of determinant one. Its first Hodge line is spanned by $(\tau,1)$, and the alternating form has upper right entry $-1$. A nonconstant germ on any plot gives positive period rank by `UpperCharts.period_pos`.

In the three elliptic charts, `Legendre.Patch.ode_sol` checks the differential equation on both coordinates of the actual solutions. `Patch.independent` checks their Wronskian. `Parameter.comparison_transition` proves compatibility of the inverse fundamental matrices in all overlaps. `Parameter.arithmeticPatch` uses that inverse for the Betti comparison when the parameter is regular over the algebraic numbers. The common flag frame is the identity, and the connection uses the Legendre equation times the differential of the parameter. `usualPatch`, `firstPatch`, `secondPatch` and `pairPatch` apply to any immersed plot in the indicated bases. `Variation.ArithmeticPatch.directSum` extends this construction to two arithmetic patches with the same marking.

Replacing the derivative column by the Euler derivative gives `Legendre.shiftedRealization`. In the coordinate $z$ with shift $c$ its inverse fundamental matrix has derivative given by left multiplication by

$$
\frac{1}{z-c}\begin{pmatrix}0&0\\-1&0\end{pmatrix}
+\frac{1}{z-c-1}\begin{pmatrix}0&1/4\\0&1\end{pmatrix}.
$$

`Legendre.logarithmicEnds` includes infinity. `shiftedRealization_filtration` identifies the filtration with the standard constant filtration in this frame. The arithmetic patch theorem for translations assumes $c$ algebraic. The logarithmic presentation works for complex $c$ when both finite poles are deleted.

## Quadratic periods

`Coordinates.UpperCharts.pointOrbitRank_zero_iff` identifies orbit dimension zero with a slope satisfying $\tau^2=a\tau+b$ for rational $a,b$. Positivity of its imaginary part excludes a rational slope. For the forward direction an integral Lie basis contains an element with nonzero lower left entry, detected by the Hodge grading. Preservation of the line supplies the equation. Conversely the rational companion matrix preserves the line and commutes with the entire point group. The Legendre slope at $1/2$ is $i$, giving `Legendre.Parameter.orbitRank_half`.

For the two shifts by zero and one on the thrice-punctured affine line, `Legendre.pair_numerical_iff` identifies the numerical subvarieties with the singletons at simultaneous quadratic periods. `pair_jetTests_iff` states that the point jet, numerical height and boundary requirements of the arithmetic curve criterion are together equivalent to finiteness of these simultaneous quadratic periods and algebraicity of their base coordinates. [Algebraicity of the parameters](../ZilberPink/LegendreAlgebraicity.lean) settles the second requirement. [The three point estimates together](../ZilberPink/LegendreArithmeticFiniteness.lean) are therefore equivalent to finiteness alone. The construction gives no bounds on the powers in the general moving test and uses no identification with geometric étale cohomology.

## Two affine elliptic parameters

Let $P\subset\mathbb C$ be finite. On $\mathbb C\setminus P$ take two parameters $A(t)=at+b$ and $B(t)=ct+d$ with $ac\ne0$, each avoiding $0,1$. Use the [Legendre period atlas](../ZilberPink/LegendreAtlas.lean) in both summands. The two finite deleted values required by $A$ are $-b/a,(1-b)/a$. The corresponding pair for $B$ is defined in the same way. The set $P$ may contain additional points.

* If the two pairs are equal, then $B=A$ or $B=1-A$. Both the period dimension $p$ and the generic orbit dimension $a(X)$ are one, and the atypical class is empty at every domain level. See [the orbit calculation](../ZilberPink/TransvectionProportional.lean) and [the classification](../ZilberPink/TransvectionClassification.lean).
* If the pairs differ, the algebraic monodromy Lie algebra is the sum of two traceless $2\times2$ blocks, of dimension six. It equals the derived Lie algebra of the generic group. Here $p=1$ and $a(X)=2$. For each summand there is a deleted value at which its loop matrix is $1+N$ with $N^2=0$, $N\ne0$, and the other loop matrix is $1$. See [the paths](../ZilberPink/TransvectionBranch.lean) and [the branch criterion](../ZilberPink/TransvectionPair.lean). The [Lie calculation](../ZilberPink/TransvectionLie.lean) uses $N$, its adjoint for the positive Weil form and their commutator to fill that traceless block. The [rank theorem](../ZilberPink/TransvectionRanks.lean) works for any two rank-two variations of the same weight with such loops on a smooth irreducible curve.

Write $E$ for the [elliptic parameters](../ZilberPink/LegendreExceptions.lean) whose marked upper half-plane ratio $\tau$ satisfies $\tau^2=u\tau+v$ for some rational $u,v$. For distinct pairs, the numerical locus is exactly $\{t\notin P\mid A(t),B(t)\in E\}$. At every domain level containing monodromy, the full finite-union assertion, including the singular-value clause, holds if and only if this set is finite. The singular-value part of the locus can depend on the level. See [the equivalence](../ZilberPink/TransvectionLocus.lean) and [the two examples](../ZilberPink/TransvectionExamples.lean).

For $A(t)=t$, $B(t)=1/2+c(t-1/2)$, every $c\ne0,\pm1$ gives these larger ranks and the numerical exception $t=1/2$. The [rational witness](../ZilberPink/TransvectionWitness.lean) takes $c=1/2$, $P=\{-1/2,0,1,3/2\}$. It gives an actual stable model, a weight-zero moving system of rank six satisfying the input conditions of [MovingImmersiveTests](../ZilberPink/MovingImmersiveTests.lean), and an arithmetic level with an attained atypical point. The generic orbit dimension for this moving system is also two and the orbit dimension at the center is zero. [The result for very general slopes](../ZilberPink/LegendreSlopeLocus.lean) proves finiteness outside a countable set. [AndreDilation](../ZilberPink/AndreDilation.lean) gives finiteness for every $c\ne0,\pm1$, including the rational witness of slope $1/2$. The moving system also satisfies finiteness, with the center in its numerical atypical locus. [The CM argument](CM.md#the-shifted-legendre-pair) gives finiteness for $t,t-1$.

### Arithmetic extension for the elliptic pair

If $P$ and the basepoint are algebraic, [the arithmetic theorem](../ZilberPink/TransvectionElliptic.lean) supplies [HasAdjoint](../ZilberPink/ScottLine.lean) for every monodromy splitting of every such affine pair. There is no distinctness condition here. Each summand has rigidity index at least two. Only its two required punctures and infinity can contribute, and each centralizer has codimension at most two in the four-dimensional matrix algebra. See [the index estimate](../ZilberPink/TransvectionAffine.lean). Rank-two infinite monodromy is [irreducible](../ZilberPink/TransvectionIrreducible.lean) by semisimplicity and finiteness of virtually solvable monodromy. This gives a [finite Galois orbit of its dyadic trace](../ZilberPink/TransvectionSparse.lean) by the rigidity criterion. The traces add, so the [adjoint criterion](../ZilberPink/AdjointTraceCriterion.lean) applies to the joint system.

The moving adjoint extends uniquely in the specified class on some open finite-index subgroup of the Galois semidirect product containing the full geometric kernel. The extension is continuous, preserves a spanning finitely generated $2$-adic lattice and takes values in the Zariski closure of the geometric image. This supplies the adjoint condition for these examples. The comparison estimates on powers remain open. For the rigidity argument see [the trace guide](TRACE.md) and [Katz, *Rigid Local Systems*, Theorem 1.1.2](https://web.math.princeton.edu/~nmk/wholebookRLScorr.pdf#page=17).

### Arithmetic frames on a moving elliptic adjoint

`Legendre.Parameter.realization_of_distinct_ends` combines the two realizations on the same moving subsystem. On a line with algebraic punctures, unequal unordered sets of finite poles suffice. At every algebraic basepoint and for each monodromy split, the moving rank is six, the arithmetic adjoint exists, and there is a logarithmic differential presentation with constant bracket and a constant algebraic filtration frame. No identification of the complex comparison with a geometric period comparison is required.

Let two affine elliptic parameters have the form $(z-a)/(b-a)$ and $(z-c)/(d-c)$, with the finite poles deleted. Assume that each factor has a nontrivial unipotent loop acting trivially on the other. For every monodromy split of the pair, `Legendre.Parameter.movingRealization` gives an actual global differential presentation of its moving subsystem. With the integral embedding $E$ and its left inverse $L$ supplied by the split, the system in this presentation is

$$
L\,\operatorname{ad}\!\left(\operatorname{diag}(U_{a,b},U_{c,d})\right)E,
\qquad
U_{a,b}=\frac{1}{z-a}\begin{pmatrix}0&0\\-1&0\end{pmatrix}
+\frac{1}{z-b}\begin{pmatrix}0&1/4\\0&1\end{pmatrix}.
$$

The comparison first converts the common reference to the local Betti markings, then applies the two inverse fundamental matrices, then restricts their conjugation action to the moving Lie algebra. Independent loops identify this algebra with the two trace-zero blocks. Each invertible block-diagonal comparison preserves it. `movingRealization_bracket` identifies the bracket with the constant bracket in the integral embedding, and `movingRealization_filtration` identifies each step of the filtration as a preimage of the standard filtration on endomorphisms. `movingRealization_flag` supplies a single invertible adapted frame with algebraic entries for all points. With algebraic poles, `movingRealization_arithmetic` proves equivariance of the differential system and bracket and logarithmic bounds at all ends including infinity.

`Fuchsian.Realization.arithmeticPatch` converts a global realization with a constant algebraic flag frame and locally arithmetic connection entries into actual Betti and de Rham data on an immersed plot. `Legendre.pairMovingPatch` and `Legendre.Dilation.movingPatch` apply to every immersed plot in the two concrete families. The latter works for every algebraic dilation factor other than $0,1,-1$, including the slope $1/2$ of the rational example with an attained atypical point.

`Legendre.Parameter.moving_numerical_iff` shows that the moving exceptions are the same simultaneous quadratic periods as for the original pair. On a line with algebraic punctures, `Legendre.Parameter.moving_pointTests_iff` gives the exact remaining content of the point jet, numerical height and boundary hypotheses together. They are equivalent to finiteness of this set and algebraicity of its base coordinates. `Legendre.pairMoving_pointTests_iff` and `Legendre.Dilation.moving_pointTests_iff` specialize the result. The algebraicity requirement on the exceptional coordinates follows from the argument below. There is no general algebraicity assertion for the comparison matrices themselves. The estimates in higher powers and finiteness of simultaneous quadratic periods are separate obligations.

## Why every transcendental slope works

The set $E$ above is [countable](../ZilberPink/LegendreExceptions.lean). Indeed, each parameter of rank zero is a special point in the single-factor system, whose generic domain has dimension one. The proof uses [countability of special subvarieties on a smooth curve](../ZilberPink/CountableCurve.lean). Both $1/2$ and $2$ belong to $E$.

In the [dilation family](../ZilberPink/LegendreDilation.lean) delete $0,1$ and the two preimages of $0,1$ under the second parameter. At $t=1/2$ both factors have rank zero. Any other simultaneous exception forces

$$
c = (s-1/2)/(t-1/2),\qquad s,t\in E,\quad t\ne 1/2.
$$

The [excluded countable set](../ZilberPink/LegendreSlopes.lean) includes zero and also allows $s=0,1$. Avoiding it keeps $t=2$ on the base, where just the first factor has rank zero. A maximal joint orbit would project to a maximal first orbit. This [second proof of the joint domain dimension](../ZilberPink/LegendreSlopeRanks.lean) needs no fundamental group computation.

The [exact union](../ZilberPink/LegendreSlopeLocus.lean) consists of the center and the intersection of the group-drop locus with the inverse image of singular periods. The latter preimage is proper and closed on the curve, hence finite. **Only the numerical locus is asserted to be a singleton.** The construction [passes to an integral sheaf](../ZilberPink/IntegralRoundTrip.lean) without changing either test.

[All excluded slopes are algebraic](../ZilberPink/LegendreTranscendental.lean). More generally, if two distinct simultaneous exceptions occur for any affine pair with nonzero slopes, the [slope and intercept of the line relating the two parameters](../ZilberPink/LegendreComplexAffine.lean) are algebraic. Thus every such line not defined over the algebraic numbers has at most one simultaneous exception.

## Algebraicity of exceptional parameters

[The algebraicity theorem](../ZilberPink/LegendreAlgebraicity.lean) concerns the actual elliptic integral. An imaginary quadratic value of $iK(1-z)/K(z)$ on the cut plane forces $z$ to be algebraic over $\mathbb Q$. In the three charts, the set $E$ is invariant under every field automorphism of $\mathbb C$. These are classical algebraicity phenomena. Compare [Sutherland, Lecture 20 on the Hilbert class polynomial](https://math.mit.edu/classes/18.783/2023/LectureNotes20.pdf#page=1) for the classical argument for $j$-invariants. Lean uses analytic correspondences and monodromy.

1. A nonscalar rational matrix fixes a quadratic period. Since the period derivative is nonzero, its fractional linear action gives an [analytic graph germ](../ZilberPink/PeriodSquareQuadratic.lean) through the diagonal. The graph leaves the diagonal.
2. On the twice-punctured square the joint domain dimension is two. At every point with a rational period match the dimension is at most one. Countably many proper special subvarieties cover these points. By [Baire’s theorem and the identity principle](../ZilberPink/PeriodSquareCover.lean), one of these subvarieties contains the germ. In particular a nonzero polynomial vanishes on it.
3. The [conjugated germ](../ZilberPink/LegendreAutBranch.lean) is again matched by a complex matrix and satisfies exactly the conjugate polynomial relations. A [smooth piece of the Zariski closure](../ZilberPink/PeriodSquarePiece.lean) and [monodromy rigidity](../ZilberPink/PeriodSquareRigid.lean) supply a rational match on a simple branch. It propagates back to the marked point.
4. The new rational matrix fixes the period there and cannot act trivially, since the conjugate graph still leaves the diagonal. Hence the conjugate parameter also belongs to $E$. The orbit is countable, which implies [algebraicity](../ZilberPink/OCBasis.lean).

More generally, a matched germ admits a rational match exactly when the two parameters satisfy a nonzero polynomial relation over $\mathbb C$. The [curve of a rational correspondence](../ZilberPink/LegendreAutDescent.lean) is defined over the algebraic numbers. Along the curve one parameter is algebraic if and only if the other is. These arguments give no uniform bound on the number of simultaneous exceptions on a specified arithmetic curve.

### Elliptic period correspondences

For a nonsingular two-by-two matrix $T$, [`Matches T u v`](../ZilberPink/LegendreMatch.lean) says $T_{00}u+T_{01}=v(T_{10}u+T_{11})$. At one point, a match by an invertible rational matrix identifies the two weight-one Hodge filtrations. The joint orbit has the same dimension as the first orbit, at most one. [`Matches.marked_orbit_eq` and `Matches.pointRank_le`](../ZilberPink/CorrespondenceRankMarked.lean) allow independent choices of marking.

Suppose two upper half-plane period charts on a smooth irreducible base satisfy a single nonsingular complex match near a point and the first period is nonconstant there. [`MatchGerm.rational`](../ZilberPink/CorrespondenceRankRational.lean) proves that the matching matrix is a nonzero complex multiple of a rational matrix. The match [continues along paths](../ZilberPink/CorrespondenceRankPath.lean) with both markings transported. Three distinct values determine a projective transformation. On returning around a loop, the two monodromy matrices have determinant one, so [the intertwining equation holds up to sign](../ZilberPink/CorrespondenceRankSign.lean). These signed equations are rational. Irreducibility of the first rank-two monodromy makes their nonsingular solutions [unique up to scalar](../ZilberPink/CorrespondenceRankSchur.lean).

For Legendre parameters $a,b$, let $x$ be a point where $a$ is not locally constant and $b=y(a-a(x))$ near $x$. If the germ $t\mapsto (a(x)+t,y(t))$ has a complex period match, [`rational_of_corresponds`](../ZilberPink/CorrespondenceRank.lean) gives a rational match of the same germ and `domain_le_of_corresponds` bounds the joint orbit dimension on the whole base by one. [`PlaneGraph.graph_of_equation`](../ZilberPink/CorrespondenceRankEquation.lean) verifies the local graph hypothesis when both pairs solve the same polynomial equation, agree at the center, and the partial derivative in the second coordinate is nonzero there. These results use the smooth model and the given period match. They do not assert the existence of an algebraic correspondence from a match at just one point.

### Conjugation of a matched Legendre germ

Write $x+t$ and $y(t)$ for two elliptic parameters outside $0,1$ near $t=0$, with $y$ analytic. `Legendre.Corresponds` means that one fixed invertible complex matrix projectively matches their two local period functions. `Legendre.Corresponds.conjugate_at_center` constructs, for every field automorphism $\sigma$ of $\mathbb C$, an actual analytic matched germ over $\sigma(x)+t$ with initial value $\sigma(y(0))$. Every derivative at zero is the conjugate of the corresponding derivative of $y$. A polynomial vanishes on one graph precisely when its conjugate vanishes on the other. This holds at a singular point of an algebraic graph, and even without a polynomial relation.

The proof uses two fundamental matrices $A,B$ of elliptic periods and derivatives, each multiplied on the left by a constant invertible matrix. Their first columns are dependent. With $v(A,B)=\det(A_{\cdot,0},B_{\cdot,1})$, the Wronskians give $v(A,B)\ne0$. Differentiating the dependence gives $y'=v(B,A)/v(A,B)$. This formula and the two Picard–Fuchs systems give a rational differential equation on the ten entries of the two parameters and the two matrices. The conjugated initial matrices are obtained by adjusting the actual local fundamental matrices at the conjugate points. The implicit function theorem solves the matching equation there, using the same nonzero vertical derivative. Iteration of the rational differential system transports the jets. Analytic uniqueness transfers the vanishing identities. No step interchanges a field automorphism with a limit.

A second version, `Legendre.Corresponds.conjugate`, starts instead with a polynomial relation with nonzero vertical derivative and an automorphism fixing the algebraic numbers. `Legendre.Corresponds.recenter` produces such a simple branch whenever the graph satisfies a nonzero polynomial. It preserves the entire ideal of the germ.

`Legendre.RationalCorresponds.recover` propagates a rational match from any sufficiently close translated center by integral chart changes and analytic uniqueness. `Legendre.PeriodSquare.Graph.rational_from_simple` therefore reduces rationality on an algebraic matched germ to rationality on simple germs with the same hull. `Legendre.PeriodSquare.Graph.exists_conjugate_rational` and `Legendre.PeriodSquare.exceptional_conjugate` in `LegendreAutDiagonal` take rationality on simple branches as an explicit argument. The second result uses a nondiagonal rational correspondence through the diagonal to detect quadratic periods at the conjugate parameter. The matrix implementing the match there can differ from the matrix at the original point.

## Elliptic period correspondences

For a nonsingular two-by-two matrix $T$, [`Matches T u v`](../ZilberPink/LegendreMatch.lean) says $T_{00}u+T_{01}=v(T_{10}u+T_{11})$. At one point, a match by an invertible rational matrix identifies the two weight-one Hodge filtrations. The joint orbit has the same dimension as the first orbit, at most one. [`Matches.marked_orbit_eq` and `Matches.pointRank_le`](../ZilberPink/CorrespondenceRankMarked.lean) allow independent choices of marking.

Suppose two upper half-plane period charts on a smooth irreducible base satisfy a single nonsingular complex match near a point and the first period is nonconstant there. [`MatchGerm.rational`](../ZilberPink/CorrespondenceRankRational.lean) proves that the matching matrix is a nonzero complex multiple of a rational matrix. The match [continues along paths](../ZilberPink/CorrespondenceRankPath.lean) with both markings transported. Three distinct values determine a projective transformation. On returning around a loop, the two monodromy matrices have determinant one, so [the intertwining equation holds up to sign](../ZilberPink/CorrespondenceRankSign.lean). These signed equations are rational. Irreducibility of the first rank-two monodromy makes their nonsingular solutions [unique up to scalar](../ZilberPink/CorrespondenceRankSchur.lean).

For Legendre parameters $a,b$, let $x$ be a point where $a$ is not locally constant and $b=y(a-a(x))$ near $x$. If the germ $t\mapsto (a(x)+t,y(t))$ has a complex period match, [`rational_of_corresponds`](../ZilberPink/CorrespondenceRank.lean) gives a rational match of the same germ and `domain_le_of_corresponds` bounds the joint orbit dimension on the whole base by one. [`PlaneGraph.graph_of_equation`](../ZilberPink/CorrespondenceRankEquation.lean) verifies the local graph hypothesis when both pairs solve the same polynomial equation, agree at the center, and the partial derivative in the second coordinate is nonzero there.

## Orbit ranks and special subvarieties of the Legendre square

The [pointwise criterion](../ZilberPink/CorrespondencePoint.lean) requires no period relation on a neighborhood. The joint orbit has dimension zero if both marked periods are imaginary quadratic. In all other cases, it has dimension one if either period is quadratic or an invertible rational matrix matches the two periods. The dimension is two otherwise. To prove necessity when neither period is quadratic, the joint Lie algebra [projects strictly](../ZilberPink/CorrespondencePointRelation.lean) with equal filtered rank. Its lowering entries are proportional. Commutators with the grading and with a lowering direction give an [intertwiner of the traceless parts](../ZilberPink/CorrespondencePointLie.lean). The space of intertwiners [descends to the rationals](../ZilberPink/CorrespondencePointDescent.lean). If both periods vary along a plot and the rank stays at most one, [one rational matrix works on a neighborhood](../ZilberPink/CorrespondencePointGerm.lean) by the Baire category theorem and analytic continuation.

For the twice-punctured Legendre line, [a rational match at one pair of parameters extends to a rationally matched graph germ](../ZilberPink/CorrespondencePointGraph.lean) by local inversion of the second period function. The [conjugate graph theorem](../ZilberPink/LegendreAlgebraicity.lean) implies [invariance of the joint orbit dimension](../ZilberPink/CorrespondencePointArithmetic.lean) under simultaneous field conjugation of the parameters. It does not require conjugating the numerical values of the periods or keeping the same matching matrix.

[`PeriodSquare.special_iff`](../ZilberPink/CorrespondencePointClassification.lean) classifies the special subvarieties. They are the whole square, the vertical and horizontal lines with one fixed quadratic period, the Zariski closures of rational period correspondences, and the points where both periods are quadratic. The classification uses countability of special subvarieties and avoidance of countably many proper closed sets.

[Every special subvariety of the square and every optimum of an arithmetic closed input is defined over the algebraic numbers](../ZilberPink/CorrespondencePointDefined.lean). The same descent holds for two Legendre parameters on any smooth irreducible stable model when both parameters commute with automorphisms fixing the algebraic numbers. In general [invariance of pointwise orbit dimension](../ZilberPink/CorrespondencePointSpecial.lean) suffices for this descent. The results do not bound the number of simultaneous quadratic points on a nonspecial curve.

## Arithmetic equations and values of elliptic correspondences

For a rationally matched germ, `Legendre.PeriodSquare.Graph.dimension_special` shows that its Zariski closure in the product of two twice-punctured lines is a proper special curve. `Graph.finite_slice` gives finite fibers for both projections. The local matching equation and the two nonzero Wronskians rule out constant projections. The countable family of proper special subvarieties contains all conjugates of the curve under automorphisms fixing the algebraic numbers. Hence `Graph.definedOverAlgebraics` gives equations over the algebraic numbers in the given Segre model. By `Graph.algebraic_of_mem_hull`, at every point of the curve, either coordinate is algebraic when the other is. `Legendre.PeriodMatch.algebraic_iff` applies this at any pair of nonsingular elliptic parameters whose periods are related by a rational fractional linear map.

`Graph.algebraic_derivatives` also proves that every Taylor derivative of a rationally matched branch over an algebraic parameter is algebraic. In fact every automorphism fixing the algebraic numbers gives another rational match at the same center with the conjugate derivatives. The second period function has locally invertible derivative, so a fixed matching matrix determines the germ uniquely. There are only countably many rational matrices. This handles a possible singularity of the plane model at the center.

## Elliptic Hodge maps in differential coordinates

Let $F_x$ and $F_y$ be the fundamental matrices whose columns are the two component period vector and its derivative at the respective parameter. `Legendre.algebraic_deRhamMap` proves that if an invertible rational matrix $T$ sends the first period line at $x$ to the first period line at $y$, then

$$
 F_y^{-1} T F_x

$$
has algebraic entries whenever $x$ is algebraic. Here $x,y\ne 0,1$.

The matching extends to a germ with algebraic derivatives. Conjugating the initial matrices by an automorphism fixing the algebraic numbers leaves the branch unchanged. The nonconstancy of the first period function forces any two matrices inducing the match on this branch to be proportional. `Legendre.PlaneGraph.MatchCurve.conjugate_proportional` therefore gives arithmetic invariance of the de Rham line. `Legendre.Patch.weighted_det` and `Legendre.det_deRhamMap` compute the determinant of the comparison as

$$
 \det(T)\,\frac{y(1-y)}{x(1-x)}.

$$
It is nonzero and algebraic. The scalar relating the conjugate comparison to the original has square one, giving every entry a finite orbit.

`Legendre.Parameter.algebraic_hodgeMap` allows an arbitrary rational linear map, including zero, sending $F^1$ into $F^1$ at two parameters in any valid local markings. `Legendre.Parameter.algebraic_eulerMap` gives the result in the logarithmic differential frames when both elliptic parameters are algebraic. These conclusions concern actual comparisons of Hodge maps. They do not bound degrees or heights, give algebraicity of the period matrices, or imply finiteness of simultaneous quadratic periods.

## Absolute elliptic Hodge endomorphisms and quadratic fields

`Legendre.Absolute.twist` sends an elliptic Betti matrix $T$ at parameters $x,y\notin\{0,1\}$ to the Betti matrix at $\sigma x,\sigma y$ obtained by applying the field automorphism $\sigma$ to the differential comparison $F_y^{-1}TF_x$. This uses the actual fundamental matrices at the conjugate parameters. Here $\sigma$ is any automorphism of $\mathbb C$, and neither parameter has to be algebraic.

If $T$ is rational and sends the source period line into the target period line, `Legendre.Absolute.hom` proves that the twisted map preserves the corresponding conjugate period lines and is a scalar multiple of a rational matrix. The weighted Wronskian yields `det_twist`, so the scalar has rational square. If $x=y$, a nonzero trace gives a rational scalar. Adding the identity settles the case of zero trace. Thus `endomorphism` and `hodge_endomorphism` prove rationality and equivariance for the Hodge torus of the actual conjugated elliptic endomorphism.

For arbitrary pairs, `tensor_product` proves rationality and Hodge compatibility of the tensor product of **any two** such twisted maps between the same fibers. A nonzero rational elliptic Hodge map is an isomorphism. The ratio of the two maps is therefore handled by the endomorphism theorem. `adjoint` identifies conjugation on endomorphisms with that of a rational period match between the conjugate fibers. The proof for individual homomorphisms between different elliptic parameters leaves open whether the scalar itself is rational.

For a quadratic period parameter $x$, `cmField_finrank` gives the degree two of the field generated by its local period ratio. By `endomorphism_field`, its elements are exactly the eigenvalues on the first Hodge line of rational Hodge endomorphisms, with a unique endomorphism for each element. `conjugate_eigenvalue` and `conjugate_slope` apply absolute comparison to an endomorphism whose eigenvalue is the period ratio. They give a rational affine relation between the conjugate of that ratio and the actual ratio at $\sigma x$. `affine_slope` removes the conjugation on the original ratio by its quadratic equation. Thus `cmField_conjugate` identifies the two fields inside $\mathbb C$. `periodMatch_conjugate` gives a rational period match at $x,\sigma x$. `periodMatch_iff_field_eq` characterizes matching of a quadratic period in terms of these fields. No statement here identifies an integral endomorphism order or bounds the discriminant.

## Finite products of elliptic systems

For a finite tuple of elliptic Hodge lines write $\tau_i$ for their slopes in the upper half-plane. Discard the positions with quadratic slope over $\mathbb Q$. On the remaining positions take the equivalence relation

$$
 i\sim j \quad\Longleftrightarrow\quad
 \tau_j=\frac{a\tau_i+b}{c\tau_i+d}
 \quad\text{for some }a,b,c,d\in\mathbb Q,\ ad-bc\ne0.

$$
The point orbit dimension of the direct sum is the number of these classes. [The formula](../ZilberPink/EllipticFactorTuple.lean) holds in any local markings, also for an empty list or repeated factors. More generally [the proof](../ZilberPink/EllipticFactorRank.lean) applies to a weight-one system with compatible rational elliptic quotients that jointly detect the flag stabilizer in its point Lie algebra. [Projection to any pair](../ZilberPink/EllipticFactorProjection.lean) identifies which coordinates of a lowering direction must vanish together. [Iterated Lie brackets](../ZilberPink/EllipticFactorIntersection.lean) produce a direction whose support is the intersection of two given supports. One can therefore isolate each class separately.

For Legendre parameters $t_i\in\mathbb C\setminus\{0,1\}$, the [class count](../ZilberPink/EllipticFactorParameters.lean) uses the slopes of the specified local period charts. Conjugating all **parameters** by any field automorphism of $\mathbb C$ preserves the count. On a smooth irreducible model stable over the algebraic numbers, suppose the parameter tuple commutes with automorphisms fixing $\overline{\mathbb Q}$ pointwise. Then every special subvariety and every optimal subvariety of an input defined over $\overline{\mathbb Q}$ is [defined over $\overline{\mathbb Q}$](../ZilberPink/EllipticFactorDescent.lean). This holds [on all external powers](../ZilberPink/EllipticFactorPower.lean) with a stable parameter model. It gives no bound on the number, degrees or heights of the optima.

### Recognizing special subvarieties

Suppose each parameter comes from a regular map $f_i$ to the twice-punctured line. A tuple $u$ specifies [constraints on an irreducible subvariety $Y$](../ZilberPink/EllipticFactorPattern.lean). Each position with quadratic period at $u_i$ has constant parameter $u_i$ on $Y$. For each pair of matching periods at $u$, the image of $Y$ by $(f_i,f_j)$ lies in the Zariski closure of a local rational period correspondence. The [generic orbit dimension $a(Y)$](../ZilberPink/EllipticFactorDomain.lean) is the minimum class count among such tuples. It is attained by the parameters at a point of $Y$.

Take the product of any smooth irreducible parameter model $D$ with $k$ copies of the [elliptic line](../ZilberPink/EllipticFactorLine.lean) or [elliptic square](../ZilberPink/EllipticFactorProduct.lean). The variation is the sum of the systems in the $k$ slots. For either product,

$$
 Y\text{ is special}\quad\Longleftrightarrow\quad \dim Y=\dim D+a(Y).

$$
Equivalently, there exists a tuple satisfying the constraints with class count $\dim Y-\dim D$. The upper dimension bound follows from [finite fibers](../ZilberPink/EllipticFactorFiber.lean) after retaining the $D$ coordinate and one representative per class. The converse dimension bound for special subvarieties uses the codimension inequality. The [period calculation](../ZilberPink/EllipticFactorFull.lean) gives $p(Y)=a(Y)$ for special $Y$, and the ambient period and orbit dimensions are both $k$ for the line or $2k$ for the square. Hence the numerical atypical class of the ambient product is empty. [For an ordinary power](../ZilberPink/EllipticFactorPeriod.lean), with $D$ a point, $p(Y)=\dim Y$ on every irreducible subvariety.

### What finiteness would require

[The reduction](../ZilberPink/EllipticFactorReduction.lean) gives an equivalence. Finiteness of optima on every closed input for every smooth model carrying regular elliptic parameters as above is equivalent to finiteness on every $\overline{\mathbb Q}$-defined input of every ordinary power of the elliptic line. Testing powers of the square is equivalent as well. [The proof](../ZilberPink/EllipticFactorTransfer.lean) uses the external-power transfer, repeats coordinates along the diagonal when passing to the square, and identifies source defects by the point formula. Finiteness on those arithmetic inputs is proved here for the square and remains open in general for higher powers. An empty numerical class on the ambient product does not establish finiteness on its subvarieties.

## Arbitrary pullbacks of the Legendre pair

On the square, [proper_optimum_iff](../ZilberPink/PeriodSquareOptima.lean) describes every proper optimum on an irreducible closed input. The input must be a curve of generic orbit dimension two, and the optimum is a point where both parameters have quadratic period ratios. If there are infinitely many such points, [the curve is defined over the algebraic numbers](../ZilberPink/PeriodSquareArithmetic.lean).

Consequently, asking for finitely many such points on each arithmetic curve of generic orbit dimension two is [equivalent](../ZilberPink/PeriodSquareFiniteness.lean) to the finite-union conclusion at all arithmetic levels for every regular pullback of the pair to a smooth base. [SchneiderConclusion](../ZilberPink/SchneiderConclusion.lean) proves the test and the pullback conclusion. The [case of image contained in a curve not defined over the algebraic numbers](../ZilberPink/PeriodSquarePullback.lean) is unconditional. For any fixed variation, [finiteness for all regular pullbacks](../ZilberPink/PullbackZilberPink.lean) is equivalent to finiteness of source optima on all its closed inputs.
