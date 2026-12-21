# A non-density criterion for the integral conjecture

**[Two singleton criteria](POINTS.md).** On complex affine opens the library’s analytic conjecture is equivalent to finiteness of maximal atypical singletons for embedded weight-one systems. On rational affine opens finiteness of optimal singletons suffices for all complex closed inputs on arithmetic bases. A separate [pointwise matching hypothesis](../ZilberPink/PointRealizationTest.lean) would extend the rational result to general complex bases. The singleton estimates and the matching hypothesis remain open.

**An open point test equivalent to the library’s analytic conjecture.** [Closed period embeddings in weight one](EMBEDDED.md) suffice for universal analytic finiteness. The test asks for one nonzero polynomial per system, independent of any height cutoff. The proof allows arbitrary integer Hodge indices. Lean also proves that universal finiteness for all supplied algebraic period factorizations is equivalent to analytic finiteness, without assuming existence of such a factorization for each system.

**Open in this library.** The statements below are equivalent. Lean proves the implications, without assuming that any of these statements is true.

| Universal assertion | Lean statement |
| --- | --- |
| Finite union with the integral local system and the analytic function sheaves on the period closures | [AnalyticZilberPink](../ZilberPink/AnalyticZilberPink.lean) |
| The union of the atypical special subvarieties is the union of finitely many of them at each arithmetic level | [IntegralZilberPink](../ZilberPink/IntegralZilberPink.lean) |
| The finite union property holds at some domain level for each system | [StalkOneLevel](../ZilberPink/StalkZilberPinkReduction.lean) |
| The union of the numerically atypical special subvarieties is not Zariski dense | [NumericalNonDensity](../ZilberPink/NumericalNonDensity.lean) |
| The numerical test holds on the remaining bases with $0<p(X)=\dim X<a(X)$ | [ImmersiveNonDensity](../ZilberPink/ImmersiveNonDensity.lean) |
| On these bases a codimension bound holds for moving systems augmented by frozen fibers | [MovingGenericBound](../ZilberPink/MovingGenericBound.lean) |

Here $p$ is the period dimension and $a$ the generic Mumford–Tate domain dimension. See [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) for the atypical-locus problem. The chosen-level closure convention is explained in [Scope](../SCOPE.md#comparison-still-needed).

**[One equivalent open problem](PROJECTIONS.md)** concerns points alone. On affine hypersurface complements of dimension $d$, for each generically immersive weight-zero system satisfying the specified monodromy conditions, find a nonzero polynomial vanishing at all $x$ with $a(x)+d<a(X)$. [Lean proves the equivalence](../ZilberPink/PolynomialZilberPink.lean). The existence of that polynomial in general is unproved. A separate [arithmetic test](../ZilberPink/AffineRationalTest.lean) uses all optima on whole rational affine complements. For period dimension at most one on stable bases, it suffices to test [the thrice-punctured sphere](CURVES.md#one-arithmetic-base-for-period-dimension-at-most-one).

## Why non-density suffices

At a **single** level, finite union implies numerical non-density because every member is proper, including every member contributed by the singularity test. For the converse, one must apply the hypothesis on other smooth bases as well.

On a smooth base there is one [nonempty Zariski open](../ZilberPink/PeriodExcessBound.lean) such that every irreducible closed $Y$ meeting it satisfies

$$
\dim Y-p(Y) \le \dim X-p(X).
$$

At a point of maximal period rank, adding $\dim X-p(X)$ affine coordinates separates equal periods locally. Take the closure on the square of the off-diagonal collisions for those coordinates and the period map. The [equal-period relation](../ZilberPink/PeriodSlicePair.lean) is algebraic. The diagonal pulls back this closure to a proper closed set. An isolated fiber estimate works for singular $Y$ as well.

Consequently a strict drop in $a-\dim$ there implies a strict drop in $a-p$. A special enlargement with the same orbit dimension still has the latter drop. On a smooth piece of each closed irreducible input this gives [non-density for drops in source defect](../ZilberPink/PeriodExcessPiece.lean). Noetherian induction gives [finiteness of optima on every closed input](../ZilberPink/PeriodExcessOptima.lean). This is where the universal quantifier is used. See the [guide to optimality](POWERS.md) for the connection with Habegger–Pila and Barroero–Dill. Geometry of the singular inverse image then gives the combined conclusion.

## Removing positive-dimensional fibers

If $p(X)<\dim X$, every period fiber is infinite. Each meets some proper hyperplane from [one countable family](../ZilberPink/PeriodSliceFibers.lean). A component of the equal-period correspondence with its second point on one such hyperplane dominates $X$. Otherwise $X$ would be covered by countably many proper closed sets. The two pullbacks on a [smooth common lift](../ZilberPink/PeriodSliceLift.lean) have identical point orbit ranks. Their source defects therefore agree. [Induction](../ZilberPink/PeriodSliceInduction.lean) now reduces to generically immersive bases, including curves. The fibers may have different dimensions.

## Exact remaining bound

Take a weight-zero system $W$ with full monodromy Lie algebra, rank at least four and $0<p_W(X)=\dim X<a_W(X)$. Only bases admitting [faithful spreads](REALIZATION.md) at all points have to be tested. Adjoin the constant Hodge structures of the fibers at any finite list of points of the same base, obtaining $W'$. The [bound](../ZilberPink/PeriodOpenDrop.lean) asks for a single nonempty Zariski open such that **every** irreducible closed $Y$ meeting it satisfies

$$
a_{W'}(X)-a_{W'}(Y)\le \dim X-\dim Y.
$$

The open may depend on the list. On a curve this includes the problem of ruling out infinitely many points with a drop of at least two.

The [moving adjoint](../ZilberPink/PeriodOrderMoving.lean) preserves $p(Y)$ for every $Y$. More generally these dimensions are determined by the [contracted algebraic subvarieties](../ZilberPink/PeriodOrderRanks.lean). They agree for systems with the same [loop trace character](../ZilberPink/PeriodOrderLoops.lean) at one point, even across different weights. This alone gives no such agreement of all the orbit dimensions.

[Section 9.1 of the manuscript](../../main.tex#L5383) chooses one witnessing fiber per relevant simple factor. The [Lean proof](MOVING.md) minimizes the dimension of a Lie algebra kernel. For a given constant summand $C$, at most $\dim\operatorname{Lie}\mathrm{MT}(C)$ frozen fibers suffice. Then removing $C$ shifts all orbit dimensions by the same constant. Forgetting extra moving slots can only decrease an orbit codimension. [PeriodFrozenDrop](../ZilberPink/PeriodFrozenDrop.lean) transfers the bound back to the original system.

## A sufficient arithmetic premise

[MovingJetTests](../ZilberPink/MovingImmersiveTests.lean) only tests systems as above whose monodromy dimension also equals their rank. It asks for a moving loop realization with the quantitative tests on its ordinary powers. [PeriodMovingCover](../ZilberPink/PeriodMovingCover.lean) handles the change of base point in a second adjoint splitting. This premise is sufficient. Its necessity has not been proved. See [Powers](POWERS.md) for the quantitative inputs.
