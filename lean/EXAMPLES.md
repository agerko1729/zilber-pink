# Worked examples with elliptic periods

Lean proves the fixed-level finite-union claim for nonconstant integral variations. The most informative family has a one-dimensional period image in a two-dimensional domain and a numerical atypical locus consisting of a single point. The result holds for **every transcendental slope**. Finiteness at the rational slope $1/2$ remains unproved in Lean.

All the examples below use the analytic Legendre period ratio. Lean constructs the lattice, filtration, polarization and local changes of marking from the integral itself. It does not identify the resulting local system with the geometric first cohomology of a family of elliptic curves.

| System | Period dimension | Generic domain dimension | Conclusion in Lean |
| --- | --- | --- | --- |
| One copy, parameter $t$ | 1 | 1 | [Finite union](ZilberPink/LegendrePair.lean) |
| Two copies, parameters $t,t-1$ | 1 | 2 | [Rank-six moving input](ZilberPink/LegendreMoving.lean). Finiteness is open here. |
| Two copies, $t,1/2+c(t-1/2)$ for $c$ outside a countable set of algebraic numbers | 1 | 2 | [Finite union at every arithmetic level](ZilberPink/LegendreAnalyticExample.lean). The numerical locus is $\{1/2\}$. |
| Same pair with $c=1/2$ | 1 | 2 | [Arithmetic example](ZilberPink/TransvectionWitness.lean) with an atypical point. Finiteness is open here. |

For the third row, [`Legendre.Dilation.exists_integral`](ZilberPink/LegendreSheafExample.lean) asserts existence of a rank-four weight-one integral sheaf with these dimensions. It also proves that there are valid arithmetic levels. [`analytic_finite`](ZilberPink/LegendreAnalyticExample.lean) uses the [analytic sheaf on the period closure](SHEAVES.md#functions-on-period-closures).

In particular, take **any integer $m\ge 2$**, for example $m=10$. The [Liouville example](ZilberPink/LegendreLiouville.lean) uses Mathlib’s convergent series $c=\sum_{n\ge 0}m^{-n!}$. It asserts the dimensions, the exact numerical locus, existence of arithmetic levels and the full conclusion at every arithmetic level for the integral sheaf.

## The marked period

Use the **parameter** $z=k^2$, where $k$ is the conventional modulus. For the classical integrals and differential equations see [NIST DLMF §19.2](https://dlmf.nist.gov/19.2), [§19.4](https://dlmf.nist.gov/19.4) and [§19.5](https://dlmf.nist.gov/19.5). For the elliptic modular functions see [§23.15](https://dlmf.nist.gov/23.15). For the related finiteness theorem on products of modular curves see [Pila, *O-minimality and the André–Oort conjecture for $\mathbb C^n$*](https://annals.math.princeton.edu/2011/173-3/p11), generalizing André’s result for two factors. The modular interpretation and that theorem are external to the Lean proofs here.

For $z$ off both real cuts the ratio is $\tau(z)=iK(1-z)/K(z)$. Lean proves [positivity of its imaginary part](ZilberPink/LegendreRatio.lean) and that [its derivative never vanishes](ZilberPink/LegendreLocalRank.lean). Put $S(z)=1-z$ and $T(z)=z/(z-1)$. The difference $\tau(T(z))-\tau(z)$ is constant on each open half-plane. The two constants have opposite signs. The order-three relation for $S\circ T$ and nonconstancy of $\tau$ imply that the constants are [units in $\mathbb Z$](ZilberPink/LegendreInteger.lean). Their ordering is unnecessary here.

The three parameters $z,T(z),T(S(z))$ give [integral triangular and inversion matrices](ZilberPink/LegendreTransition.lean) for the atlas. For $t,t-1$, [crossing paths](ZilberPink/LegendreCrossing.lean) starting at $1+i$ cross the real axis only at the prescribed value and end at $1-i$. Returning along a different crossing gives [two independent transvections](ZilberPink/LegendreLoops.lean). The general argument below works for arbitrary distinct branch sets.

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

For the two shifts by zero and one on the thrice-punctured affine line, `Legendre.pair_numerical_iff` identifies the numerical subvarieties with the singletons at simultaneous quadratic periods. `pair_jetTests_iff` states that the point jet, numerical height and boundary requirements of the arithmetic curve criterion are together equivalent to finiteness of these simultaneous quadratic periods and algebraicity of their base coordinates. [Algebraicity of the parameters](ZilberPink/LegendreAlgebraicity.lean) settles the second requirement. [The three point estimates together](ZilberPink/LegendreArithmeticFiniteness.lean) are therefore equivalent to finiteness alone. The construction gives no bounds on the powers in the general moving test and uses no identification with geometric étale cohomology.

## Two affine elliptic parameters

Let $P\subset\mathbb C$ be finite. On $\mathbb C\setminus P$ take two parameters $A(t)=at+b$ and $B(t)=ct+d$ with $ac\ne0$, each avoiding $0,1$. Use the [Legendre period atlas](ZilberPink/LegendreAtlas.lean) in both summands. The two finite deleted values required by $A$ are $-b/a,(1-b)/a$. The corresponding pair for $B$ is defined in the same way. The set $P$ may contain additional points.

* If the two pairs are equal, then $B=A$ or $B=1-A$. Both the period dimension $p$ and the generic orbit dimension $a(X)$ are one, and the atypical class is empty at every domain level. See [the orbit calculation](ZilberPink/TransvectionProportional.lean) and [the classification](ZilberPink/TransvectionClassification.lean).
* If the pairs differ, the algebraic monodromy Lie algebra is the sum of two traceless $2\times2$ blocks, of dimension six. It equals the derived Lie algebra of the generic group. Here $p=1$ and $a(X)=2$. For each summand there is a deleted value at which its loop matrix is $1+N$ with $N^2=0$, $N\ne0$, and the other loop matrix is $1$. See [the paths](ZilberPink/TransvectionBranch.lean) and [the branch criterion](ZilberPink/TransvectionPair.lean). The [Lie calculation](ZilberPink/TransvectionLie.lean) uses $N$, its adjoint for the positive Weil form and their commutator to fill that traceless block. The [rank theorem](ZilberPink/TransvectionRanks.lean) works for any two rank-two variations of the same weight with such loops on a smooth irreducible curve.

Write $E$ for the [elliptic parameters](ZilberPink/LegendreExceptions.lean) whose marked upper half-plane ratio $\tau$ satisfies $\tau^2=u\tau+v$ for some rational $u,v$. For distinct pairs, the numerical locus is exactly $\{t\notin P\mid A(t),B(t)\in E\}$. At every domain level containing monodromy, the full finite-union assertion, including the singular-value clause, holds if and only if this set is finite. The singular-value part of the locus can depend on the level. See [the equivalence](ZilberPink/TransvectionLocus.lean) and [the two examples](ZilberPink/TransvectionExamples.lean).

For $A(t)=t$, $B(t)=1/2+c(t-1/2)$, every $c\ne0,\pm1$ gives these larger ranks and the numerical exception $t=1/2$. The [rational witness](ZilberPink/TransvectionWitness.lean) takes $c=1/2$, $P=\{-1/2,0,1,3/2\}$. It gives an actual stable model, a weight-zero moving system of rank six satisfying the input conditions of [MovingImmersiveTests](ZilberPink/MovingImmersiveTests.lean), and an arithmetic level with an attained atypical point. The generic orbit dimension for this moving system is also two and the orbit dimension at the center is zero. [The result for very general slopes](ZilberPink/LegendreSlopeLocus.lean) proves finiteness outside a countable set. Finiteness of simultaneous exceptions remains open in Lean for the rational witness and for the shifted pair $t,t-1$.

### Arithmetic extension for the elliptic pair

If $P$ and the basepoint are algebraic, [the arithmetic theorem](ZilberPink/TransvectionElliptic.lean) supplies [HasAdjoint](ZilberPink/ScottLine.lean) for every monodromy splitting of every such affine pair. There is no distinctness condition here. Each summand has rigidity index at least two. Only its two required punctures and infinity can contribute, and each centralizer has codimension at most two in the four-dimensional matrix algebra. See [the index estimate](ZilberPink/TransvectionAffine.lean). Rank-two infinite monodromy is [irreducible](ZilberPink/TransvectionIrreducible.lean) by semisimplicity and finiteness of virtually solvable monodromy. This gives a [finite Galois orbit of its dyadic trace](ZilberPink/TransvectionSparse.lean) by the rigidity criterion. The traces add, so the [adjoint criterion](ZilberPink/AdjointTraceCriterion.lean) applies to the joint system.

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

The set $E$ above is [countable](ZilberPink/LegendreExceptions.lean). Indeed, each parameter of rank zero is a special point in the single-factor system, whose generic domain has dimension one. The proof uses [countability of special subvarieties on a smooth curve](ZilberPink/CountableCurve.lean). Both $1/2$ and $2$ belong to $E$.

In the [dilation family](ZilberPink/LegendreDilation.lean) delete $0,1$ and the two preimages of $0,1$ under the second parameter. At $t=1/2$ both factors have rank zero. Any other simultaneous exception forces

$$
c = (s-1/2)/(t-1/2),\qquad s,t\in E,\quad t\ne 1/2.
$$

The [excluded countable set](ZilberPink/LegendreSlopes.lean) includes zero and also allows $s=0,1$. Avoiding it keeps $t=2$ on the base, where just the first factor has rank zero. A maximal joint orbit would project to a maximal first orbit. This [second proof of the joint domain dimension](ZilberPink/LegendreSlopeRanks.lean) needs no fundamental group computation.

The [exact union](ZilberPink/LegendreSlopeLocus.lean) consists of the center and the intersection of the group-drop locus with the inverse image of singular periods. The latter preimage is proper and closed on the curve, hence finite. **Only the numerical locus is asserted to be a singleton.** The construction [passes to an integral sheaf](ZilberPink/IntegralRoundTrip.lean) without changing either test.

[All excluded slopes are algebraic](ZilberPink/LegendreTranscendental.lean). More generally, if two distinct simultaneous exceptions occur for any affine pair with nonzero slopes, the [slope and intercept of the line relating the two parameters](ZilberPink/LegendreComplexAffine.lean) are algebraic. Thus every such line not defined over the algebraic numbers has at most one simultaneous exception.

## Algebraicity of exceptional parameters

[The algebraicity theorem](ZilberPink/LegendreAlgebraicity.lean) concerns the actual elliptic integral. An imaginary quadratic value of $iK(1-z)/K(z)$ on the cut plane forces $z$ to be algebraic over $\mathbb Q$. In the three charts, the set $E$ is invariant under every field automorphism of $\mathbb C$. These are classical algebraicity phenomena. Compare [Sutherland, Lecture 20 on the Hilbert class polynomial](https://math.mit.edu/classes/18.783/2023/LectureNotes20.pdf#page=1) for the classical argument for $j$-invariants. Lean uses analytic correspondences and monodromy.

1. A nonscalar rational matrix fixes a quadratic period. Since the period derivative is nonzero, its fractional linear action gives an [analytic graph germ](ZilberPink/PeriodSquareQuadratic.lean) through the diagonal. The graph leaves the diagonal.
2. On the twice-punctured square the joint domain dimension is two. At every point with a rational period match the dimension is at most one. Countably many proper special subvarieties cover these points. By [Baire’s theorem and the identity principle](ZilberPink/PeriodSquareCover.lean), one of these subvarieties contains the germ. In particular a nonzero polynomial vanishes on it.
3. The [conjugated germ](ZilberPink/LegendreAutBranch.lean) is again matched by a complex matrix and satisfies exactly the conjugate polynomial relations. A [smooth piece of the Zariski closure](ZilberPink/PeriodSquarePiece.lean) and [monodromy rigidity](ZilberPink/PeriodSquareRigid.lean) supply a rational match on a simple branch. It propagates back to the marked point.
4. The new rational matrix fixes the period there and cannot act trivially, since the conjugate graph still leaves the diagonal. Hence the conjugate parameter also belongs to $E$. The orbit is countable, which implies [algebraicity](ZilberPink/OCBasis.lean).

More generally, a matched germ admits a rational match exactly when the two parameters satisfy a nonzero polynomial relation over $\mathbb C$. The [curve of a rational correspondence](ZilberPink/LegendreAutDescent.lean) is defined over the algebraic numbers. Along the curve one parameter is algebraic if and only if the other is. These arguments give no uniform bound on the number of simultaneous exceptions on a specified arithmetic curve.

### Elliptic period correspondences

For a nonsingular two-by-two matrix $T$, [`Matches T u v`](ZilberPink/LegendreMatch.lean) says $T_{00}u+T_{01}=v(T_{10}u+T_{11})$. At one point, a match by an invertible rational matrix identifies the two weight-one Hodge filtrations. The joint orbit has the same dimension as the first orbit, at most one. [`Matches.marked_orbit_eq` and `Matches.pointRank_le`](ZilberPink/CorrespondenceRankMarked.lean) allow independent choices of marking.

Suppose two upper half-plane period charts on a smooth irreducible base satisfy a single nonsingular complex match near a point and the first period is nonconstant there. [`MatchGerm.rational`](ZilberPink/CorrespondenceRankRational.lean) proves that the matching matrix is a nonzero complex multiple of a rational matrix. The match [continues along paths](ZilberPink/CorrespondenceRankPath.lean) with both markings transported. Three distinct values determine a projective transformation. On returning around a loop, the two monodromy matrices have determinant one, so [the intertwining equation holds up to sign](ZilberPink/CorrespondenceRankSign.lean). These signed equations are rational. Irreducibility of the first rank-two monodromy makes their nonsingular solutions [unique up to scalar](ZilberPink/CorrespondenceRankSchur.lean).

For Legendre parameters $a,b$, let $x$ be a point where $a$ is not locally constant and $b=y(a-a(x))$ near $x$. If the germ $t\mapsto (a(x)+t,y(t))$ has a complex period match, [`rational_of_corresponds`](ZilberPink/CorrespondenceRank.lean) gives a rational match of the same germ and `domain_le_of_corresponds` bounds the joint orbit dimension on the whole base by one. [`PlaneGraph.graph_of_equation`](ZilberPink/CorrespondenceRankEquation.lean) verifies the local graph hypothesis when both pairs solve the same polynomial equation, agree at the center, and the partial derivative in the second coordinate is nonzero there. These results use the smooth model and the given period match. They do not assert the existence of an algebraic correspondence from a match at just one point.

### Conjugation of a matched Legendre germ

Write $x+t$ and $y(t)$ for two elliptic parameters outside $0,1$ near $t=0$, with $y$ analytic. `Legendre.Corresponds` means that one fixed invertible complex matrix projectively matches their two local period functions. `Legendre.Corresponds.conjugate_at_center` constructs, for every field automorphism $\sigma$ of $\mathbb C$, an actual analytic matched germ over $\sigma(x)+t$ with initial value $\sigma(y(0))$. Every derivative at zero is the conjugate of the corresponding derivative of $y$. A polynomial vanishes on one graph precisely when its conjugate vanishes on the other. This holds at a singular point of an algebraic graph, and even without a polynomial relation.

The proof uses two fundamental matrices $A,B$ of elliptic periods and derivatives, each multiplied on the left by a constant invertible matrix. Their first columns are dependent. With $v(A,B)=\det(A_{\cdot,0},B_{\cdot,1})$, the Wronskians give $v(A,B)\ne0$. Differentiating the dependence gives $y'=v(B,A)/v(A,B)$. This formula and the two Picard–Fuchs systems give a rational differential equation on the ten entries of the two parameters and the two matrices. The conjugated initial matrices are obtained by adjusting the actual local fundamental matrices at the conjugate points. The implicit function theorem solves the matching equation there, using the same nonzero vertical derivative. Iteration of the rational differential system transports the jets. Analytic uniqueness transfers the vanishing identities. No step interchanges a field automorphism with a limit.

A second version, `Legendre.Corresponds.conjugate`, starts instead with a polynomial relation with nonzero vertical derivative and an automorphism fixing the algebraic numbers. `Legendre.Corresponds.recenter` produces such a simple branch whenever the graph satisfies a nonzero polynomial. It preserves the entire ideal of the germ.

`Legendre.RationalCorresponds.recover` propagates a rational match from any sufficiently close translated center by integral chart changes and analytic uniqueness. `Legendre.PeriodSquare.Graph.rational_from_simple` therefore reduces rationality on an algebraic matched germ to rationality on simple germs with the same hull. `Legendre.PeriodSquare.Graph.exists_conjugate_rational` and `Legendre.PeriodSquare.exceptional_conjugate` in `LegendreAutDiagonal` take rationality on simple branches as an explicit argument. The second result uses a nondiagonal rational correspondence through the diagonal to detect quadratic periods at the conjugate parameter. The matrix implementing the match there can differ from the matrix at the original point.
