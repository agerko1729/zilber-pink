# Local dimension in §9

[DomainGeometry](ZilberPink/DomainGeometry.lean) proves the two inequalities used in Lemma 9.2 of the [manuscript](../main.tex). Let $Z\subseteq Y$ be irreducible, with $Z$ special for the given variation on the smooth base. Write $d$ for algebraic dimension, $p$ for maximal period rank and $a$ for maximal flag-orbit rank. The result is

$$
d(Y)-p(Y)\le d(Z)-p(Z),\qquad
d(Y)-d(Z)\le a(Y)-a(Z).
$$

For this pair, `inequalities_of_covers` uses **analytic covers** of $Z$ and $Y$ and **Zariski closedness** of the transported point-group containment loci for the variation. There is no local-ring, resolution, equidimensionality or fiber-dimension premise. The proof uses an extremum near a possibly singular center. It gives an alternative to the local-period-domain argument of the manuscript.

## A rank estimate at a possibly singular point

Let $x\in Z$ have a local parametrization $B$ of $Z$ of dimension $d(Z)$. Consider a set of points of $Y$ accumulating at $x$. Assume it avoids an algebraic exceptional set and that near $x$ its classical closure contains a full-dimensional immersed plot of $Y$ through every point off the exceptional set. These are the properties used in [RegularSheet](ZilberPink/RegularSheet.lean). The set need not be an analytic branch.

For an ambient holomorphic germ $F$, assume on this closure near $x$ that $F(y)=F(x)$ implies $y\in Z$. Suppose $m$ bounds the rank of $F$ on every nearby full-dimensional immersed plot of $Y$. Then [fiber_rank_bound](ZilberPink/FiberRankBound.lean) gives

$$
d(Y)-m\le d(Z)-\operatorname{rank}D(F\circ B)(0).
$$

1. [Add](ZilberPink/IsolatingCoordinates.lean) $d(Z)-\operatorname{rank}D(F\circ B)(0)$ holomorphic coordinates $Q$ whose differentials separate the kernel. The augmented map $T=(F-F(x),Q-Q(x))$ has an isolated zero on the closure. This uses local recovery of the parameters of $B$ and injectivity of the augmented differential there.
2. In a compact neighborhood in a projective coordinate chart $A$, choose a point of the set with smaller $\|T\|^2$ than on the boundary of the neighborhood in the closure. If the boundary is empty there is no restriction. Take a polynomial $g$ in chart coordinates vanishing on the exceptional set and nonzero at this point. For large $\lambda>0$, maximize
   $$
   |g|\exp\big(\|A\|^2-\lambda\|T\|^2\big)
   $$
   on the intersection with the closure. The [maximum](ZilberPink/DampedMaximum.lean) occurs in the interior, off the exceptional set. Hence one can differentiate on an immersed plot through the maximizing point. The norm squares here are sums of squared moduli.
3. Take a [local logarithm](ZilberPink/LeviBarrier.lean) of the nonvanishing factor. At the resulting minimum the [Levi form inequality](ZilberPink/LeviMinimum.lean) gives $\|DA(v)\|^2\le\lambda\|DT(v)\|^2$ on that plot. Lean proves this along each complex line. A violation would give a strict local minimum of the real part of a holomorphic function. [Immersion](ZilberPink/ImmersedDerivative.lean) implies injectivity of $DT$. Comparing ranks and subtracting the number of added coordinates gives the estimate.

The rank comparison uses the upper bound $m$ near the center. It allows the rank on $Y$ to drop at $x$. This local extremum argument does not address the global monodromy energy estimate of §3.

## Where to choose the center

The definition of $p(Z)$ uses plots that might land in the singular locus. [GenericSubmersion](ZilberPink/GenericSubmersion.lean) proves that for an ambient holomorphic map on a classical open set with nonmeagre image of $Z$ there, one finds a full-dimensional chart in $Z$ with surjective differential, avoiding any prescribed proper algebraic subset.

Consider what happens if removing the exceptional set makes the image meagre. [Noetherianity](ZilberPink/MinimalImage.lean) gives a minimal closed remainder. One of its components $W\subsetneq Z$ still has nonmeagre image where it is regular and disjoint from the other components. [RegularImage](ZilberPink/RegularImage.lean) uses countably many charts and analytic images with local sections to find a point of $W$ where the differential is surjective and the value misses the meagre image of the complement of the remainder. Locally the fiber in $Z$ lies in $W$. The regular points of $Z$ off an exceptional set accumulate there by continuation in the analytic cover. With $m$ the target dimension, the rank estimate forces $d(Z)\le d(W)$, a contradiction.

[PeriodSubmersion](ZilberPink/PeriodSubmersion.lean) projects the flag coordinates onto as many independent coordinates as the attained period rank. The image contains a nonempty open set. On the resulting regular chart, the maximal rank persists in a neighborhood. [CoveredRanks](ZilberPink/CoveredRanks.lean) chooses a point there attaining both the maximal group and orbit dimensions. The three maxima thus occur together off any proper algebraic exceptional set. By [generic isolation](ZilberPink/GenericIsolation.lean), one can arrange that the germ of the preimage of the complex point-group orbit is contained in $Z$.

## Two maps on the same closure

1. In a flat marking near the center, [OrbitSheet](ZilberPink/OrbitSheet.lean) selects regular points of $Y$ with germs controlled by a single rational group $G$ of orbit rank $a(Y)$ at the center. The center lies in the closure. Near it, the marked point groups on the closure lie in $G$. Full-dimensional plots exist in the closure off the chosen exceptional set. [SpecialSheet](ZilberPink/SpecialSheet.lean) uses only these properties. It does not require the whole germ of $Y$ at the center to be controlled by $G$.
2. In the polarized frame $B$ at the center, write nearby flags using a [lowering unipotent matrix](ZilberPink/VariationGauge.lean) $R$. For a rational group containing the reference Hodge torus, [LowerGrade](ZilberPink/LowerGrade.lean) proves that $\operatorname{grade}(BR^{-1})-\operatorname{grade}(B)$ belongs to its Lie algebra exactly when $BRB^{-1}$ belongs to the group. The proof uses an integral line detector. The difference strictly lowers the grading. The [linear quotient](ZilberPink/LowerEquations.lean) of the lowering directions for $G$ by those for the reference point group gives $a(Y)-a(Z)$ [holomorphic equations](ZilberPink/OrbitEquations.lean). **Only where the marked point group is contained in $G$** does the theorem identify their common zeros with the orbit condition. On the chosen closure the central fiber therefore lies in $Z$. The target dimension bounds the rank, giving $d(Y)-d(Z)\le a(Y)-a(Z)$.
3. In the same marking, [flag coordinates](ZilberPink/FlagCoordinates.lean) have rank at most $p(Y)$ on nearby immersed plots of $Y$ and rank $p(Z)$ on the chosen chart of $Z$. Equality of flags implies the orbit condition. The rank estimate gives $d(Y)-p(Y)\le d(Z)-p(Z)$.

## What remains

The [cover condition](ZilberPink/ChartGluing.lean) requires propagation between charts by chains of directed overlaps. A countable list of smooth parametrizations on algebraic strata alone does not prove it. General cover existence and algebraicity of the transported loci remain open here. The latter reduces to the weight-zero bounded class theorem of [Cattani–Deligne–Kaplan](https://arxiv.org/pdf/alg-geom/9402009#page=2) through [an explicit sufficient presentation](ZilberPink/BoundedPresentation.lean).

[ComparisonInputs](ZilberPink/ComparisonInputs.lean) combines these results with finiteness of the optima on the base and on the test input, or with [arithmetic comparison families](COMPARISON.md) that would imply the finiteness. The [scope guide](SCOPE.md) explains the remaining comparison between flag germs and the analytic period quotient.
