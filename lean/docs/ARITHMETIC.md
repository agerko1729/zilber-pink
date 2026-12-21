# Arithmetic comparisons and their limits

[Arithmetic closure and powers](ENVELOPES.md) explains when descent holds at singular as well as smooth points, and what changes if only arithmetic competitors are counted.

**Zilber–Pink remains open in this library.** The [main equivalence](../THEOREM.md) with the uniform projector estimate does not require arithmetic charts or descent. This page explains a correction to a different route, closer to §§7–9 of the [conditional manuscript](../../main.tex).

[A local theorem on the point’s arithmetic envelope](FIELD.md) gives a different route. A relative orbit drop forces failure of a first-order arithmetic relation in one transported projector. Allowing exceptions with uniformly bounded denominators gives an [exact reformulation of the rational point problem](../ZilberPink/BKUFieldExceptions.lean).

## Correction to the power hypothesis

[Lean proves `¬ ArithmeticPowerComparisons`](../ZilberPink/BKUPowerObstruction.lean). Through [commit e8ed7ac](https://github.com/agerko1729/zilber-pink/blob/e8ed7acd44b5182672dd6efd1d0b47d4b886d2fa/lean/ZilberPink/AtypicalLocusResidual.lean#L34-L46), one reduction required height, interior and boundary comparisons for **every** weight-zero variation on a base stable over the algebraic numbers. Its implication was vacuous. The [manuscript, §8](../../main.tex#L4690-L4712) asks for systems with specified path-geometric presentations. The formal counterexamples below have no such presentation supplied. They refute the unrestricted quantifier in the old Lean reduction. They give no counterexample to the manuscript’s restricted estimates or to Zilber–Pink.

The [corrected reduction](../ZilberPink/BKURealizations.lean) distinguishes three propositions.

| Proposition | What has to exist or be finite |
| --- | --- |
| `RemainingRealizations` | A moving loop realization on a stable target in each remaining case. The test excludes cases already handled by dominance. |
| `StablePowerFiniteness` | On every ordinary power of every stable-base weight-zero system, each arithmetic closed input has finitely many **complex** optima. Those optima can have arbitrary fields of definition. |
| `CurveAndHigherPowers` | On each required source, one realization whose ordinary powers have this finiteness property. |

Here and below, “arithmetic” for an input means defined over $\overline{\mathbb Q}$ in the given model. Lean proves

$$
\begin{aligned}
\texttt{StablePowerFiniteness}&\iff\texttt{RationalPointTest},\\
\texttt{CurveAndHigherPowers}&\iff\texttt{RemainingRealizations}\ \land\ \texttt{BKU.Conjecture}.
\end{aligned}
$$

In particular, assuming `RemainingRealizations`, the conjecture is equivalent to the [rational point problem](POINTS.md). The original comparison estimates on the powers of **one chosen moving adjoint** per stable system suffice for `StablePowerFiniteness`. No transfer of those estimates to a fixed summand is assumed. The [transfer of finiteness](../ZilberPink/ABZMoving.lean) is proved. Both `RemainingRealizations` and `RationalPointTest` remain open.

The types of `BKU.of_comparisons`, `analyticZilberPink_of_remaining` and the reductions using residual ideals or positive lines now require `StablePowerFiniteness`. The old definition is retained to state its negation.

## Two counterexamples

1. On any stable base, take the constant polarized integral weight-one system with first Hodge line of slope $\sqrt{2}+i$. Pass to its [endomorphisms](../ZilberPink/BKUSlopeEnd.lean). This gives rank four and weight zero, an algebraic splitting and a positive orbit dimension. On a singleton defined over $\overline{\mathbb Q}$ the [ordinary comparison](../ZilberPink/BKUComparisonPoint.lean) would force orbit rank zero. Indeed the below-filtration entries [vanish on the comparison germ](../ZilberPink/BKUAlgebraicFlag.lean), so the tangent of the marking preserves the filtration. The representative condition puts the point Lie algebra inside that tangent space. The unrestricted measurement estimates entail the representative condition. They therefore fail on the first power, even over a point.
2. Take the rank-six moving adjoint of the [reciprocal Legendre pair](../ZilberPink/LegendreReciprocalLoops.lean). Its generic orbit dimension is two on a curve. Adjoin one constant copy of a very general fiber $u$. The [rank-twelve system](../ZilberPink/BKUFrozenExample.lean) has period dimension one, generic orbit dimension four and point orbit dimension two at $u$. The singleton $\{u\}$ is optimal and has no equations over $\overline{\mathbb Q}$. The arithmetic optima are finite, the height test holds on the eligible arithmetic points, and the escape test is vacuous since the chart costs are bounded. Moreover **each closed input has only finitely many complex optima**, and the analytic Zilber–Pink conclusion holds after every regular pullback from a smooth irreducible model at any admissible arithmetic level containing the pullback monodromy. Arithmetic charts exist. Yet the [strict jet inequality fails](../ZilberPink/BKUPointObstruction.lean) at $u$ in every such chart. Before adjoining the fixed fiber, [`moving_optimum_tests`](../ZilberPink/BKUFrozenExample.lean) proves the three tests using [arithmetic patches and the independent simultaneous CM calculation](../ZilberPink/LegendreReciprocalTests.lean). Here the escape condition is `MotionEscapeTest` on a punctured line. Known finiteness and descent preclude escape and make the interior rank trigger eventually false. For the moving system alone, this proof supplies no estimate when the trigger is active.

Here are the two independent arguments for the second example.

* [Finiteness](../ZilberPink/BKUFrozenFinite.lean) holds for **every** transcendental $u$. In the auxiliary weight-one system, the four Legendre parameters are $u,F(u),t,F(t)$, where $F(t)=(2t-1)/(t+1)$. Both fixed parameters are transcendental because $F$ has a rational inverse. A projection of full orbit rank three uses three distinct slots, so at least one coordinate is constant transcendental. Its closure cannot have equations over the algebraic numbers. This verifies the [triple criterion](CM.md#curves-with-nonarithmetic-three-slot-projections) and hence gives finiteness. The [argument on curves](../ZilberPink/BKUFrozenTriple.lean) allows arbitrarily many constant transcendental parameters besides two unrestricted parameters. Local Hodge representations transfer finiteness to the adjoints.
* [Failure of comparison](../ZilberPink/BKUPointObstruction.lean) uses a **very general** choice ensuring optimality of $\{u\}$. [Charts persist](../ZilberPink/BKUFrozenCharts.lean) since the constant summand admits a frame with zero connection and standard flag. For constant samples at the exceptional singleton, representatives exist. In each patch, for each representative, the rank trigger holds and the inequality fails simultaneously for all degrees and all positive orders on a set in the ultrafilter that may depend on the representative. This concerns the weight in the [stated jet test](../ZilberPink/HorizontalJetTest.lean). No holomorphic group-valued germ is asserted for an arbitrary representative. More generally, take any stable base and an arithmetic input with finitely many arithmetic optima. Fix an arithmetic patch at a complex optimal singleton, a nonnegative precision and a scale tending to infinity along the ultrafilter. Then the constant-sample comparison in that patch is equivalent to descent of the singleton.

The choice of fiber uses [simultaneous avoidance](../ZilberPink/BKUFrozenRank.lean). For any system $V$ with full monodromy Lie algebra on $S$, [one fiber $u$ works](../ZilberPink/BKUFrozenArithmetic.lean) for every arithmetic irreducible $Y$. For $W=\underline{V_u}\oplus V$,

$$
a_W(Y)=a_V(Y)+a_V(S).
$$

Hence on **every** input the optima computed among arithmetic competitors alone are unchanged. If $a_V(S)>\dim S$, a proper complex optimum through $u$ fails to descend. This is why replacing complex competitors by arithmetic ones in the finiteness statement would lose information.

## Estimates for a chosen system

[`BKU.RelativeComparisons`](../ZilberPink/BKUBandRoute.lean) restricts the sources to a [finite list of moving systems](../ZilberPink/RationalPowerRepresentatives.lean) per rational principal open $B=\{q\ne0\}$ and lattice rank. For each such $V$, test only irreducible arithmetic inputs $Y$ of positive period dimension containing at least one point of orbit loss at least two relative to $Y$.

Choose a weight-zero system $W$ on $B$. At some base point $z$ where $V$ has full monodromy Lie algebra, one complex linear map on the matrix spaces must send the matrix of **every** loop in $W$ to that of the same loop in $V$. Then [every optimum for $V$ is an optimum for $W$](../ZilberPink/BKULoopOptima.lean). The estimates need only hold for the chosen $W$. Descent of all its optima already entails descent of the source optima on this input. A realization on a cover or a larger base alone does not provide the required system on $B$. Taking $W=V$ works for the loop comparison. The choice can depend on $Y$.

The three estimates in [`OptimumTest`](../ZilberPink/BKUBandCriterion.lean) have distinct roles.

* [Interior](../ZilberPink/BKURelativePatches.lean). Arithmetic de Rham patches must exist around each classical limit on $Y$. The displaced samples need only lie on proper optima in $Y$, for either all complex competitors or only arithmetic competitors. An [order inequality](../ZilberPink/HorizontalJetTest.lean) is requested only if the **generic** orbit rank of the sampled optimum is smaller than that of the arithmetic base component of the representative and the latter has positive group dimension. Extra rank loss at an individual sample inside the optimum does not trigger the test.
* [Height](../ZilberPink/BKUOptimumBands.lean). Choose one generic marking per optimum among arithmetic competitors, at a common reference point. With these choices fixed across all depths, test the two-vector congruence below.
* [Escape](../ZilberPink/BKUPathJets.lean). For separated samples of growing arithmetic optima tending to the boundary, require nearby representatives and the jet inequality in the prescribed path markings. The [metric bound in those markings](SECTORS.md#marking-the-period-on-a-principal-affine-open) is a theorem. The general supply of representatives satisfying the comparison is open.

For a fixed weight-zero $W$, arithmetic $Y$ and controlled choice of paths, Lean proves that the conjunction is **equivalent to** the existence of arithmetic charts on $Y$ together with finiteness and descent of all complex optima on $Y$. The [forward proof](../ZilberPink/BKURelativeDescent.lean) first excludes growing sequences of optima among arithmetic competitors. It then approximates the points of each proper complex optimum by arithmetic loci of no larger defect. The [converse](../ZilberPink/BKUJetConverse.lean) uses finiteness and descent to make those competitors agree. Along the ultrafilter a sequence of optima becomes constant. Its [fixed arithmetic equations](../ZilberPink/BKUDescentComponents.lean) hold on the representative’s component. The rank inequality triggering the interior test cannot hold and there is no escaping sequence. This direction supplies no method to manufacture comparison estimates before descent is known.

[Globally](../ZilberPink/BKURelativeModels.lean), `RelativeComparisons` is equivalent to `RationalPointTest` together with `RelativeRealizations`. The latter requires loop comparisons, arithmetic charts and descent of optima on the chosen systems. It contains no finiteness assertion. Either [`RemainingRealizations`](../ZilberPink/AtypicalLocusResidual.lean) or a [trace criterion on punctured lines](CONNECTIONS.md) then gives the passage from the rational point test to the conjecture. The relative estimates and the passage to complex bases remain open.

## What the congruence tests

Use the one padded tensor format of $W$. Let $n$ be its number of coordinates and $G$ the group at the chosen generic mark. For every fixed integer $k\ge1$, for all sufficiently large $L$, test the optima of chart cost at most $L^k$. At each, take integral vectors $u,v$ and an integer $t$ with

$$
 \|u\|_\infty < 2^{nL} < \|v\|_\infty \le 2^{n(L+1)},\qquad
 1\le t\le 2^{nL},\qquad
 u\equiv tv\pmod{2^{(n+1)L}}.
$$

If $G$ fixes $v$, require that it fix $u$. There are finitely many candidates at each budget and depth. This does not make the Hodge predicates decidable by an effective algorithm.

The [change of scales](../ZilberPink/BKUBandScales.lean) needs monotonicity only in the budget. [Division with simultaneous remainders](../ZilberPink/BKUVectorBands.lean) bounds the size needed to span all integral fixed vectors over $\mathbb Q$. This controls intrinsic height. Alternatively [the band estimate at singletons](../ZilberPink/BKUMarkedBands.lean) in the same paths as the escape test is equivalent to `ShortPointBits`. For this stronger [pointwise route](../ZilberPink/BKURelativeBands.lean), only points on strict defect drops enter the local estimates. See the [unconditional bound for distinguishing two vectors](COMPARISON.md#precision-needed-to-distinguish-one-integral-hodge-tensor) and the missing improvement in its coefficient.
