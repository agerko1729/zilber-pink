# Testing Zilber–Pink on pairs of irreducible factors

The [isolated point criterion](ISOLATION.md) further restricts the lists and the points that need to be tested.

[The residual point estimate](JOINT.md#the-loss-that-must-involve-a-larger-factor) can require the first member of the certifying pair to have generic domain dimension greater than one. An independent [arithmetic point test](TORI.md#exact-point-test-for-this-class) remains open even for the class with only small domains and period-zero terms.

For a sum of pullbacks from punctured affine lines, [Lean proves a uniform denominator bound on a restricted locus](CORRESPONDENCES.md#retaining-individual-images-on-products). Each point must lie in an irreducible subvariety on which some pair loses at least two orbit dimensions and both separate image closures are unchanged. In general a pointwise loss does not supply such a curve or higher-dimensional subvariety.

[A smaller set of exceptional points](ENVELOPES.md#the-remaining-points-on-a-complex-input) suffices for the second estimate over rational bases.

**Open in Lean.** The uniform estimate below is [equivalent](../ZilberPink/ZilberPinkFactors.lean) to Zilber–Pink for the analytic period closure. The equivalence includes the singularity clause and period dimension zero. [Existence of algebraic period models](SHEAVES.md#levels-in-the-generic-group) is a separate assertion in the algebraic formulation. The [scope of the translation](../README.md#statement-and-hypotheses) and [axiom audit](../Audit.lean) are independent of these mathematical hypotheses.

[The equivalence with the proper-map formulation](../THEOREM.md) uses the same open estimate.

An [alternative over rational bases](FIELD.md#return-to-zilberpink) requires the pair bound only for algebraic points, together with a different projector bound for specified nonalgebraic points.

## A uniform bound on one pair

Let $B$ be the complement of the zero set of a nonzero complex polynomial in $d>0$ variables. Fix a list $L$ of distinct weight-zero polarized integral systems on $B$, of length at most $2(d+1)$. Each [factor](../ZilberPink/IrredFactorsList.lean) has rationally irreducible monodromy, with full monodromy Lie algebra of dimension equal to its lattice rank. The factors have no monodromy invariants, have positive period dimension and have rank $3$, $6$ or at least $8$. The definition uses a common marking point. Rational irreducibility allows several simple ideals over $\mathbb C$. There is no upper bound on the rank.

Write $a_L(Y)$ for the generic orbit dimension of the sum on an irreducible input $Y$, and $a_L(x)$ for its value at a point. Suppose $a_L(B)>d$. The [estimate](../ZilberPink/PairProjectorComplex.lean) asks for **one bound $N$ for the list on this base**. At every $x$ with

$$
a_L(B)-a_L(x)>d,
$$

choose two members $U,V$ of $L$, possibly equal. They can depend on $x$. Put $W=U\oplus V$. In an integral fiber marking, find a rational Lie subalgebra $R$ of the endomorphisms of $W_x$ containing the Hodge grading at $x$ after complexification. The two requirements are

* $\dim R_{\mathbb C}-\dim(R_{\mathbb C}\cap F^0\operatorname{End}(W_x))<a_W(B)$,
* an integer of absolute value between $1$ and $N$ clears the entries of the orthogonal projector onto $R$ for the induced polarization.

The [certificate](../ZilberPink/PairProjectorBound.lean) gives only a strict loss on the selected pair. It does not require that loss to exceed $d$ and does not bound the sizes of the cleared entries. [The single-system test](PROJECTORS.md) uses different quantifiers.

The strict inequality matters. [Lean gives a counterexample](../ZilberPink/BKUSharp.lean) on a one-dimensional principal open, with at most two distinct irreducible moving factors and generic orbit dimension two. A uniform denominator bound exists at losses of two but fails if loss one is admitted. In the [reciprocal Legendre pair](../ZilberPink/BKUBorderline.lean) the points of loss exactly one are Zariski dense. A uniform bound on even one certifying pair per point would contradict this density.

## Proof of the equivalence

* The [decomposition](../ZilberPink/IrredFactorsList.lean) of a moving system with the specified full Lie dimension preserves total lattice rank and all orbit dimensions. It uses proper rational invariant subspaces of the moving adjoint and induction on rank. The new systems need not be irreducible over $\mathbb C$.
* If the point drops are dense, [selection](../ZilberPink/IrredFactorsComplex.lean) gives one short list retaining a dense set of drops. Pointwise selections can be different. There are only finitely many available sublists, and the input is irreducible.
* A bound $N$ makes the points certified on each pair [non-dense](../ZilberPink/PairProjectorDense.lean) by algebraicity of bounded Hodge loci. There are finitely many pairs. This proves the needed non-density for the sum.
* Conversely, [finitely many optima](../ZilberPink/PairProjectorFinite.lean) cover the points of strict defect drop by proper subvarieties on which orbit dimension drops. For each such subvariety some pair already loses orbit dimension. Its generic Lie projector gives one clearing bound there, including points with extra Hodge tensors. Take a common upper bound.

## Rational bases

On a principal open cut out by a rational polynomial there are [two estimates](../ZilberPink/PairProjectorRational.lean). Together they are equivalent to the [rational point test](POINTS.md). Their equivalence to the analytic conjecture uses [ordinary conjugate traces](../ZilberPink/PermutedSpinCountable.lean), still open in general.

1. Use the whole-base test above at algebraic points.
2. Let $Y$ be any irreducible closed input. Write $Y^{\rm ar}$ for the smallest closed subvariety defined over the algebraic numbers containing it, and $t=\dim Y^{\rm ar}$. Test lists of length at most $2(t+1)$ with $a_L(Y)>t$. The bound may depend on $Y$. In the pair test use $a_W(Y)$. Require the bound only at $x\in Y$ with

$$
 a_L(Y)-a_L(x)>t,\qquad
 a_L(x^{\rm ar})-a_L(x)>\dim x^{\rm ar}.
$$

The second inequality excludes algebraic points. [Taking external powers](../ZilberPink/IrredFactorsRational.lean) pays the dimension difference $t-\dim Y$ once and absorbs the loss from a fixed summand. [Finiteness against arithmetic competitors](../ZilberPink/IrredFactorsGain.lean) then gives a dense set of points satisfying the second inequality if the first holds densely. [The second test is empty](../ZilberPink/PairProjectorResidual.lean) when every simple monodromy ideal of every factor is rational and three-dimensional. The first test still applies in that case.

## Unconditional finiteness for split ternary ideals

[Arbitrary fixed factors](../ZilberPink/MatchSpinSmall.lean) are allowed if the generic Hodge orbit of the original variation has dimension at most two. Require rational three-dimensional simple monodromy ideals, each containing a nonzero rational vector null for the induced polarization on the moving adjoint. This case has no fullness or weight hypothesis. [The proper-map conclusion](../ZilberPink/BKUCases.lean) includes the singularity clause.

There is a second version. [Lean proves analytic Zilber–Pink](../ZilberPink/MatchSpinConclusion.lean) on arbitrary smooth models, at every admissible level and after regular pullback, under the following structural hypotheses.

1. The generic Hodge and monodromy Lie algebras agree. The dimension of the monodromy Lie algebra is at most six.
2. Each simple complex monodromy ideal is three-dimensional and rational.
3. Each ideal contains a nonzero rational vector null for the induced polarization of the moving adjoint.

The proof gives optimal finiteness on every closed input. Conditions 2 and 3 and the dimension bound alone suffice for the moving adjoint. All ideal conditions can be tested in a single marking. The three-dimensional ideals may be permuted by monodromy. [Arithmeticity of special subvarieties](SPECTRA.md#arithmetic-special-subvarieties-for-permuted-factors) on an arithmetic principal open works without the dimension bound or condition 3. This arithmeticity result concerns fields of definition.

### Compressing a pointwise comparison

For two systems $U,T$ of the same weight put $g(T)=a_{U\oplus T}(x)-a_T(x)$. A [sublist of any list](../ZilberPink/MatchCompression.lean) with sum $T$ preserves $g(T)$ and has length at most $a_U(x)-g(T)$. When two nested ideals of independent motions in $U$ have the same filtered rank, [intersecting both with any further such ideal](../ZilberPink/MatchGap.lean) preserves that equality. This follows by applying the dimension formula to negative adjoint weights. Hence the algorithm may discard a slot whenever adjoining it leaves $g$ unchanged. Every retained slot decreases $g$ by at least one.

In particular a match of one fiber by any external power requires [at most $a_U(x)$ target slots](../ZilberPink/MatchPower.lean). The target system itself can have arbitrary orbit dimension. [Changing weight by passing to endomorphisms on the target](../ZilberPink/MatchPowerRepresentation.lean) also allows a representation on the source side that may lose rank.

Consequently, for a weight-zero system of generic orbit dimension at most two, it suffices that at **every point** the fiber be [represented by an elliptically decomposable Hodge structure](../ZilberPink/MatchElliptic.lean). There is no regularity assumption on the choice of comparison. The Legendre targets needed have at most two slots, so [optimal finiteness there](CM.md#finiteness-on-the-legendre-square) is unconditional. The larger-period version retains a Legendre power test.

### Elliptic structures for rationally isotropic ternary blocks

Suppose a polarized weight-zero Hodge structure admits [`Dimension.Splits`](../ZilberPink/SpinDimensionDefs.lean) into finitely many polarized ternary blocks of indices −1, 0 and 1. The rational projections and sections intertwine the tori, and the sum of the section–projection composites is the identity. Assume each ternary polarization has a nonzero isotropic vector over ℚ.

[`Frame.ellipticLift`](../ZilberPink/SpinEllipticFrame.lean) puts the highest line into the form spanned by (τ², τ, 1) for τ in the upper half-plane after a rational change of coordinates. The [traceless pencil](../ZilberPink/SpinGraphTransfer.lean) realizes this block in the endomorphisms of the elliptic Hodge structure at τ. Adding a trivial scalar line [recovers all its endomorphisms](../ZilberPink/SpinEllipticEnd.lean). Taking endomorphisms preserves the orbit dimension, and [rank-preserving representations combine under direct sums](../ZilberPink/SpinSweepRanks.lean).

[`Splits.exists_elliptic_ranked`](../ZilberPink/SpinEllipticRank.lean) gives a [constant weight-one elliptic sum](../ZilberPink/SpinEllipticList.lean) representing the original point structure, with equal simultaneous orbit dimension. [`Splits.exists_elliptic_compressed`](../ZilberPink/SpinEllipticRank.lean) reduces the number of projections in its elliptic decomposition to this dimension. [Compression](../ZilberPink/EllipticPowerTest.lean) retains one representative of each rational projective equivalence class of nonquadratic slopes. It keeps the same elliptic sum and changes the projections used to detect its filtration. The construction applies to individual fibers and gives no global lifting of a variation or its monodromy to elliptic systems.

## Check the statements

From the `lean` directory run `lake build ZilberPink.PairProjectorResidual ZilberPink.MatchSpinConclusion`. The following commands in a file passed to `lake env lean` display the open estimate, the equivalence and the special case.

```lean
import ZilberPink.PairProjectorResidual
import ZilberPink.MatchSpinConclusion

#print ZilberPink.Coordinates.PairProjector.ComplexEstimate
#check ZilberPink.Coordinates.analyticZilberPink_iff_pairProjectors
#print axioms ZilberPink.Coordinates.analyticZilberPink_iff_pairProjectors

#check ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.zilberPink_le_six
#print axioms ZilberPink.Fuchsian.SpinSquare.Dimension.TernaryIdeals.zilberPink_le_six
```

## Fixed summands and the test on a single power

For a weighted variation `W` on a smooth irreducible model `B`, [`ShortPower.Test d W`](../ZilberPink/ShortPowerTest.lean) asks for finitely many optima of the defect $a(Y)-\dim Y$ on every irreducible closed input of dimension at most $d$ in the external power with $2(d+1)$ slots. Here $a$ is the generic Hodge orbit dimension. The generic period dimension is denoted by $p$.

A [match](../ZilberPink/ShortPowerCriterion.lean) assigns to each source point some finite tuple of target points such that adjoining the source fiber preserves the tuple’s orbit rank. Both the tuple and its length may vary without a regularity requirement. [Joining two matches](../ZilberPink/FrozenPowerJoin.lean) uses simultaneous projection to the two target tuples. This works even when the tuples share Hodge relations.

[`Test.finite_fixed` and `Test.finite_moving`](../ZilberPink/FrozenPowerTest.lean) allow an arbitrary period-zero summand. In particular, when the source has $p\le d$, it suffices to match its moving adjoint to a weight-zero target satisfying the test. The proof pairs the moving system with one frozen moving fiber at a time. Adding a period-zero system [preserves every period dimension](../ZilberPink/FrozenPowerPeriod.lean). The conclusion is finiteness of optima on every closed input. For a [locally represented system](../ZilberPink/FrozenPowerInputs.lean), the period bound is needed only on the final system. The [test itself is invariant](../ZilberPink/FrozenPowerInvariant.lean) under adding a period-zero summand or passing to the moving adjoint.

[`test_iff_relative_pairs`](../ZilberPink/FrozenPowerRelative.lean) gives an equivalent condition entirely on the same power. Write $g(x,y)$ for the [joint orbit rank of the two fibers minus the orbit rank at $x$](../ZilberPink/GradingOrbitPair.lean). Take any irreducible closed $Y$ there with $p(Y)=\dim Y\le d$. For every Zariski dense subset $S\subseteq Y$ and every $u,v\in Y$, one must find $x,y\in S$ with

$$
g(u,v)\le g(x,y)+\dim Y.
$$

There is no restriction to algebraic points. An [alternative criterion](../ZilberPink/FrozenPowerCriterion.lean) uses matched weight-zero systems of lattice rank at least four on arbitrary smooth irreducible bases with $0<p=\dim\le d$. Their monodromy Lie algebra must be full, have dimension equal to the lattice rank and have zero invariant space. In that setting [the pair inequality](../ZilberPink/FrozenPowerPairs.lean) uses the generic orbit dimension on the left. A [finite intersection of open sets](../ZilberPink/FrozenPowerPoints.lean) handles the fixed summand.

For [pointwise elliptic decompositions](../ZilberPink/FrozenPowerElliptic.lean), the Legendre test is necessary and sufficient for finiteness in the entire class with arbitrary weight-one period-zero summands and generic period dimension at most $d$. Necessity uses the empty summand. At $d=1$ the equivalent conditions are [`ArithmeticTriples` and `RemainingPairs`](../ZilberPink/DisjointCuspResidual.lean). These equivalences leave the estimates themselves open.

A [pointwise match of the moving adjoint](../ZilberPink/MatchGenerated.lean) by a weight-zero target passes to local Hodge representations, [sums](../ZilberPink/MatchGeneratedSum.lean) and [regular pullbacks](../ZilberPink/MatchGeneratedPull.lean). For the endomorphism system of the Legendre variation, [finiteness on an individual closed input](../ZilberPink/MatchEllipticMoving.lean) only requires the orbit dimension bound of two on that input.
