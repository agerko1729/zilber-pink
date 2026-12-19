# Lean formalization

**Partial. The general Zilber–Pink claim for integral variations has no unconditional Lean proof here.** The project separates a proposed geometric statement, a checked implication with explicit premises and unconditional special cases. OpenAI’s Codex was used to write and check the files.

## Statement and hypotheses

Begin with the [finite-union conjecture and unconditional cases](ZilberPink/AtypicalLocus.lean), the [conditional implications](ZilberPink/AtypicalLocusReduction.lean), and [their hypotheses](POWERS.md). The latter use only ordinary powers on the bases chosen to realize the moving adjoint.

The [general reduction](ZilberPink/AtypicalLocusHigher.lean) takes three separate inputs. For each smooth pullback it needs a suitable [arithmetic realization of the moving Lie system](REALIZATION.md), [comparison estimates on ordinary powers](POWERS.md) of the chosen realization, and [algebraicity and properness results for period images](ALGEBRAICITY.md) in higher period dimension. [A second reduction](ZilberPink/AtypicalLocusSpread.lean) restricts the realization test to bases with a split exact sequence of fundamental groups in a pointed arithmetic spread. Checking either implication leaves those inputs to be proved.

See [ArithmeticFiniteness.lean](ZilberPink/ArithmeticFiniteness.lean) and the [guide to the chosen quotient](QUOTIENT.md). `ArithmeticFiniteness` is an **open proposition**. On a smooth irreducible quasi-projective base, it tests the singularities of the period-image closure in the connected domain of the generic Mumford–Tate group. The group contains monodromy and is commensurable with the integral generic group preserving the domain. Finite stabilizers are allowed.

<details>
<summary>Additional formulations, comparisons and proof guides</summary>

The [period guide](PERIOD.md) explains another route with [three open premises](ZilberPink/ABARealization.lean). It also explains the [conditional compact theorem](ZilberPink/ABFEstimate.lean) using a polynomial height estimate, low comparison sections and a linear upper bound on mean order of vanishing. Existence of arithmetic patches and these estimates remains open.

The [height guide](HEIGHT.md) reduces the intrinsic-height estimate to arithmetic tests in a fixed degree. The [punctured-disk theorem](QUOTIENT.md#period-limits-and-local-monodromy) proves extension for finite monodromy and escape from compact sets for infinite-order monodromy.

See the [jet tests](JETS.md) for the rank equivalence and the dyadic lattice calculation. The [boundary guide](SECTORS.md) covers descent from arithmetic competitors, polynomial growth in a sector marking and the remaining affine comparison hypothesis. Some [noncompact product cases](QUOTIENT.md#noncompact-products-with-constant-periods-on-the-fibers) satisfy the required period geometry.

[Local monodromy and fixed-base finiteness](MONODROMY.md) covers holomorphic punctured disks and the rational local systems of fixed-rank variations. [The affine comparison](AFFINE.md) covers dominance, uniform separation on the base, sampling in a fixed analytic patch and the remaining Lie and size hypotheses in §8.

The [arithmetic curve and direct image](REALIZATION.md#direct-image-and-the-trace-orbit) implement a reduction to a punctured line. [Filtered Lie descent](DESCENT.md#descent-through-a-finite-cover-of-an-open-set) is proved for flat complex comparisons once given on a finite cover of an open. Both the arithmetic trace estimate and the construction of the filtered comparison remain open.

For the analytic and arithmetic steps see [trace comparison](TRACE.md), [energy](ENERGY.md) and [filtered descent](DESCENT.md). These guides state the hypotheses for the individual implications, including the distinctions between the energy infima, the arithmetic return estimates and the local tests on filtered objects.

[ArithmeticReduction.lean](ZilberPink/ArithmeticReduction.lean) proves equivalence with the restricted problem for integral isometries in rank at least four, with positive period dimension and domain dimension at least two. On compact bases, the restriction also requires the period rank to be strictly below the domain dimension. The implication `arithmeticFiniteness_of_inputs` uses [PeriodInputs](ZilberPink/PeriodFiniteness.lean) or, at full rank on a noncompact base, two [geometric conditions](ZilberPink/ClosedFullDomain.lean). The universal premise `ArithmeticInputs` has no general proof here.

[Realization of the moving variation](REALIZATION.md) covers extension into the geometric matrix closure, the integral Betti construction on the square and local reconstruction from circle rotations. [Filtered descent](DESCENT.md) covers simultaneous algebraic coordinates and local analytic comparison under explicit scalar tests. [Separated parameters](PARAMETERS.md) covers regular leaf charts, including a polynomial order estimate for nonlinear fields. Construction of the compatible arithmetic and filtered objects in §§4–7 remains open.

On **every smooth base** [the fixed-part theorem](ZilberPink/NFFixedPart.lean) holds and the [moving summand](MOVING.md#algebraic-monodromy) realizes the monodromy Lie algebra. [Both classes are empty](ZilberPink/SMDomain.lean) if the moving orbit dimension is at most one and the chosen level preserves that Lie algebra. In particular monodromy Lie dimension at most three suffices at the arithmetic level generated by monodromy and the integral domain group. Without the preservation assumption the numerical class is still empty. [Both finiteness conclusions](ZilberPink/SmallMovingEveryLevel.lean) hold in this range at **every** allowed level. [Compact extensions](ZilberPink/GOCompactExtension.lean) also give the full period dimension result on open bases.

The [general implication](ZilberPink/MRConclusion.lean) separates three open inputs. They are arithmetic realization on a total space, finiteness on its arithmetic powers, and noncompact Hodge and period geometry. [An inclusion on the loop representations](ZilberPink/MRInclusion.lean) is sufficient for the transfer between existing variations. The [tensor subquotient version](ZilberPink/TSArithmetic.lean) also allows lists with several pure weights.

[The power reduction](ZilberPink/CFConclusion.lean) proves `PowerInputs → ArithmeticFiniteness`. It uses an actual [Hodge quotient on a cover](ZilberPink/CFRealization.lean), arithmetic finiteness for a variation on the stable model and its external powers, and geometry of the original periods on noncompact bases. All three requirements are open in general. Lean proves the [passage to arbitrary complex inputs](COMPARISON.md#powers-and-complex-inputs) using joint orbit dimensions, uniform component bounds and coefficient families. It does not construct the general arithmetic family of §6.

A formulation with an arbitrary closed test is in [Conjecture.lean](ZilberPink/Conjecture.lean). `ZilberPink.Coordinates.StrongFiniteness` is a **definition of a proposition**. It uses a strengthened closed-input formulation of [Baldi–Klingler–Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). See the [mathematical scope](SCOPE.md) for the conventions and the missing comparison with the usual geometric objects.

[ImageConclusion.lean](ZilberPink/ImageConclusion.lean) states the two conclusions using parallel transport of point groups and maximal ranks of holomorphic flag germs. [SmoothImage](ZilberPink/SmoothImage.lean) proves its **equivalence** with the coordinate conclusion in each reference fiber on every smooth irreducible base. No extra conditions on the subvarieties are needed. The [period map modulo monodromy](ZilberPink/PeriodQuotient.lean) also admits [larger quotient groups](ZilberPink/ChosenQuotient.lean). The [polarized quotient](ZilberPink/PolarizedQuotient.lean) is Hausdorff for integral isometries. The [conclusion in a chosen quotient](ZilberPink/ChosenConclusion.lean) treats a test subset with proper Zariski closed inverse image. For a torsion-free group of integral isometries, [open quotient charts](ZilberPink/PolarizedSlice.lean) and [holomorphic transitions](ZilberPink/PolarizedTransitions.lean) give an intrinsic test of regularity on the topological closure of the image. The [function criterion](ZilberPink/QuotientRegularity.lean) agrees with that chart test when the charts exist. A [model of the closure germs](ZilberPink/PeriodModel.lean) suffices in general. The identification with the usual reduced analytic image in the Mumford–Tate quotient remains open.

[`strongFiniteness_of_restrictedFamilies`](ZilberPink/ComparisonLoci.lean) isolates two sufficient premises that refer to the given variation. Its transported containment loci must be Zariski closed. For a fixed closed input $A$, [`imageConclusion_of_comparisonLoci`](ZilberPink/ComparisonLoci.lean) needs a comparison family only for members $Y$ of a **finite list**. Take the whole base and the irreducible components of $A$, then keep only those $Y$ with a point where the orbit dimension is at least two below $a(Y)$. The other members have finite optima by the [orbit spread bound](ZilberPink/OrbitSpread.lean).

A second implication is [`strongFiniteness_of_comparisonInputs`](ZilberPink/ComparisonInputs.lean). For a **single variation** on a smooth irreducible base, `imageConclusion_of_comparison_families` proves both conclusions for every closed test input given two hypotheses.

1. In weight zero, the [images of invariant selections of bounded integral classes are Zariski closed](ZilberPink/ClassAlgebraicity.lean). This is equivalent to `HasBoundedComponents`. The sharper theorem `imageConclusion_of_tensor_components` only requires this property for the weight-zero tensor variations associated to the given variation.
2. For this variation each irreducible input admits an [arithmetic comparison family](ZilberPink/ComparisonFamilies.lean). The estimates are on an auxiliary arithmetic model of a power of the family.

The [algebraicity guide](ALGEBRAICITY.md) proves the first input on smooth projective bases and gives a sufficient condition at the missing boundary of a quasi-projective base. **Neither input is proved in full generality.** The [§8 guide](COMPARISON.md) specifies the required graph comparisons and the substantial size hypotheses. The family asks for estimates on optima only. On a smooth stable model with arithmetic input, [these estimates](ZilberPink/OptimalGraphEstimates.lean) are **equivalent in every dimension** to finiteness and arithmetic descent of the optima. This holds for arbitrary costs. In the converse the graph tests are vacuous. The [cost audit](ZilberPink/GraphCostAudit.lean) and [curve test](ZilberPink/GraphCurve.lean) concern an earlier stronger hypothesis. The §§2–7 results do not yet construct the comparisons.

There is a shorter route if the finiteness of the optima on the base and on the test input is known. On a smooth base, the [§9 proof](GEOMETRY.md) derives both local dimension inequalities from Zariski closedness of the transported containment loci alone. [`imageConclusion_of_finite_optima`](ZilberPink/ComparisonInputs.lean) uses that closedness and the two finiteness results. Earlier reductions involving analytic branches, dominating models or abstract costs are described in [SCOPE](SCOPE.md).

</details>

## Results without the general comparison hypotheses

- **[In the generic domain](ZilberPink/DomainFiniteness.lean), both classes are empty** if the rank is at most three, the period dimension is zero, or the domain dimension is at most one. This holds for any arithmetic level above, and more generally with just a finite-index subgroup contained in the integral generic group. The [compact criteria](ZilberPink/DomainCurves.lean) and [height tests](ZilberPink/DomainHeights.lean) hold at the original level.
- [Moving domain of dimension at most one](ZilberPink/SmallMovingEveryLevel.lean) gives both finiteness and properness conclusions at all arithmetic levels, even if the fixed factor enlarges the full domain.
- **[Compact bases of full period rank](ZilberPink/CompactFullDomain.lean)** satisfy both finiteness conclusions in every lattice rank. The numerical class is empty. The combined locus is the full preimage of the singular set of the domain quotient. Its irreducible components are special. At [torsion-free level](ZilberPink/CompactFullRank.lean) the preimage is empty.

[LowDomainOptima](ZilberPink/LowDomainOptima.lean) proves **finiteness of the optimal subvarieties** for every closed input on any irreducible base in the coordinate model with $a(S)\le 1$, including all ranks up to three. They are precisely the irreducible components of the input. On a stable model they are defined over the algebraic numbers whenever the input is. This result requires neither smoothness nor analytic covers. On a smooth base with closed transported loci, [`imageConclusion_domain_le_one`](ZilberPink/ComparisonInputs.lean) proves the two conclusions in arbitrary base dimension.

<details>
<summary>Further results and special cases</summary>

- For every variation in this model, the [period rank](ZilberPink/PeriodRank.lean) is attained and [does not exceed the domain dimension](ZilberPink/PeriodDomain.lean) or [the dimension of the source](ZilberPink/PeriodDimension.lean), even on a singular base. If the period and domain dimensions of the base coincide, the numerical atypical locus is empty.
- The [lattice covering](ZilberPink/LatticeCover.lean) and the [equivalent statement with local horizontal frames](ZilberPink/LocalLattice.lean) use Mathlib’s topology on bundles and ordinary parallel transport. [Monodromy](ZilberPink/PathContinuation.lean) normalizes the point group at a point of maximal group dimension on a smooth base.
- For any subvariety of an irreducible base, [the rank of the marked period image](ZilberPink/ImageRank.lean) equals the period dimension defined using plots. [ProjectivePaths](ZilberPink/ProjectivePaths.lean) proves path connectedness even for nonempty Zariski opens of singular irreducible subvarieties.
- A [holomorphic flag germ in the real point-group orbit](ZilberPink/RealOrbitGerm.lean) attains the complex orbit rank. The [real infinitesimal orbit rank](ZilberPink/RealOrbit.lean) is twice this number.
- [SmoothRanks](ZilberPink/SmoothRanks.lean) proves joint attainment of all three maxima on a Zariski dense set of regular points of each subvariety of a smooth base. [SmoothPeriod](ZilberPink/SmoothPeriod.lean) computes the period dimension from any relative open germ, including at a singular point.
- The entire coordinate conclusion holds for [constant variations](ZilberPink/Constant.lean) and [single Hodge types](ZilberPink/TateType.lean), including rank one.
- [SmoothNumerical](ZilberPink/SmoothNumerical.lean) proves **emptiness of the numerical atypical class** in ranks at most three, in any dimension on a smooth base. With zero period rank both conclusions hold in every lattice rank and dimension.
- **[In the ambient polarized quotient](ZilberPink/PeriodSingular.lean), both atypical classes are empty** for any group of integral isometries containing monodromy, in ranks at most three or at period dimension zero. Domain dimension at most one suffices in any rank when the group preserves the generic group. The group conditions are automatic for actual monodromy. No image model, arithmetic comparison or compactness is assumed.
- [On smooth irreducible compact bases](ZilberPink/CompactPeriodSingular.lean) in any rank the singular preimage is proper and [Zariski closed](QUOTIENT.md#local-equations-in-every-period-dimension). If the period dimension is at most one, the singular values are finite. At period dimension one, both conclusions together are [equivalent](ZilberPink/ExceptionalPeriods.lean) to finiteness of the distinct periods where the orbit dimension drops by at least two. **This finiteness is open in general.**
- [For a prescribed quotient test](ZilberPink/SaturatedConclusion.lean) with proper Zariski closed preimage, both conclusions hold in ranks at most three on every smooth irreducible base, for any rational subgroup containing monodromy. At period rank at most one the combined conclusion adds no finiteness hypothesis to the numerical one.
- **[On smooth irreducible projective bases](ZilberPink/ProjectiveFiniteness.lean) of any dimension**, both conclusions hold for every Zariski closed input in ranks at most three, or when the pointwise orbit dimensions differ by at most one.
- **[In ranks at most three](ZilberPink/SmoothCurves.lean), on every smooth irreducible curve, both conclusions hold for every closed input.** No restriction on monodromy, compactness or period rank is imposed. This also gives the statement by paths and germs. [AffineLine](ZilberPink/AffineLine.lean) includes a concrete model for the line minus finitely many points.
- In every rank, Lean proves [local holomorphic equations](ZilberPink/AnalyticTransport.lean) for the transported containment locus along every plot, and [in ambient charts](ZilberPink/AnalyticZeroSet.lean) on smooth bases. These test finitely many local copies of a single reference [integral tensor](ZilberPink/Detector.lean). [Chow’s theorem](ZilberPink/AnalyticConeChow.lean) gives [Zariski closedness](ZilberPink/ProjectiveClasses.lean) in every rank on smooth projective bases. [Boundary equations](ZilberPink/BoundaryAlgebraicity.lean) characterize the remaining algebraicity question on noncompact bases.

[CurveCriterion](ZilberPink/CurveCriterion.lean) gives an exact test in **every rank** on every smooth irreducible curve. For each closed input, both conclusions hold if and only if there are finitely many points where the orbit dimension drops by at least two from the base maximum. **Finiteness of these points in general is open here.** The equivalence also holds on a possibly singular base of dimension at most one with a connected analytic plot cover.

[CurveOptima](ZilberPink/CurveOptima.lean) identifies the optima of the whole smooth curve in every rank. They are the curve itself and exactly the numerical exceptions. For any closed input the two conclusions together are equivalent to finiteness of the optima of the whole curve. One comparison family on that curve thus suffices, without any bounded class hypothesis.

[OrbitSpread](ZilberPink/OrbitSpread.lean) proves that on a closed input in any dimension the optima are exactly its components if the pointwise orbit dimensions differ by at most one within each component. With this bound on the entire base, smoothness and closed transported loci also give both conclusions and an empty numerical class.

[GraphSpread](ZilberPink/GraphSpread.lean) proves the restricted graph hypotheses on arithmetic inputs with this bound. [IdentityFamily](ZilberPink/IdentityFamily.lean) constructs comparison families whenever graph estimates already hold on the original smooth arithmetic model. [PointComparison](ZilberPink/PointComparison.lean) treats every point on any smooth base. This gives comparison families on every irreducible input of a smooth stable curve in ranks at most three.

[CountableOptima](ZilberPink/CountableOptima.lean) gives countability of the optima in all ranks on smooth curves, including every finitely punctured affine line.

On a smooth base Lean compares [nested generic point groups by parallel transport](ZilberPink/SmoothGroupPath.lean), proves [strict decrease of domain dimension](ZilberPink/SmoothOrbit.lean) for proper special inclusions and identifies [special components](ZilberPink/SmoothSpecial.lean). The reduction to spaces of bounded integral classes [constructs the weight-zero variation](ZilberPink/TwistVariation.lean) and [proves the image formula](ZilberPink/AlgebraicTransport.lean).

In every rank, [bounded tensor detection](TENSORS.md) fixes the tensor formats using only the rank and Hodge indices. The [compact basis criterion](ZilberPink/CompactBasisCriterion.lean) is exact. On a smooth projective base the chosen period conclusion holds if and only if the generic Hodge basis sizes of the maximal members of both classes are uniformly bounded in a reference lattice, allowing a separate isometry for each member. Another equivalent test bounds [detector self-pairings](ZilberPink/CompactDetectorCriterion.lean). **Both size bounds remain open in general.**

In the ordinary comparison, [full Lie inclusion](ZilberPink/MarkedLieDescent.lean) follows under the approximation and marked descent hypotheses. In the precision comparison, [low flag tests](ZilberPink/PrecisionFlagTests.lean) follow from a marked basis cost at most the growing scale and compatible coordinate and sample data.

Lean also proves [incidence recovery](ZilberPink/IncidenceRecovery.lean) and [Northcott finiteness](ZilberPink/HeightCost.lean) for a given presentation. Bounds on polynomial degree, field degree and normalized projective coefficient height permit only finitely many distinct loci. The degree and height estimates needed in the geometric application are open here.

[GenericImmersion](ZilberPink/GenericImmersion.lean) constructs a full-dimensional holomorphic parametrization around each point of a nonempty Zariski open of any irreducible subvariety. [PatchComparison](ZilberPink/PatchComparison.lean) uses it in the **conditional** arithmetic descent argument. [Algebraicity of the tensor loci](ZilberPink/TensorMarkedDescent.lean) suffices for marked descent. [On an arithmetic envelope of dimension at most one](ZilberPink/CurveSheet.lean), even this algebraicity premise drops out. The required arithmetic comparison representatives remain unconstructed in general. In [one constant rank-two example on the affine line](ZilberPink/AffineObstruction.lean) **no** choice of ordinary graph works, even over the envelope of a nonarithmetic point. The narrower graph conditions in the proof skip this case and hold for that example.

The [scope guide](SCOPE.md) includes the other cases and maps the proofs and unproved inputs to the manuscript.

</details>

### Reducing period dimension one to a curve

At period rank at most one and at any rational domain level containing monodromy, [the singular locus of the entire period-image closure is finite](ZilberPink/ADFFiniteness.lean). [Every period fiber](ZilberPink/ACPFiber.lean) and [every transported containment locus](ZilberPink/ADHAlgebraicity.lean) is Zariski closed. At rank one, [the finite-union assertion](CURVES.md) is equivalent to finiteness of numerical optima on a single smooth curve, even for noncompact bases and levels with torsion. The general numerical finiteness assertion on curves remains open here. [The relation of equal periods](CURVES.md#algebraicity-of-the-equal-period-relation) is algebraic at period rank at most one, with uniform bounds on the equations of all fibers.

At period rank one a [projective curve](CURVES.md#a-generic-algebraic-model-of-a-period-curve) classifies the periods by a regular map on a nonempty Zariski open. Only finitely many periods and curve points are missed.

[The general reduction](ZilberPink/AtypicalLocusHigher.lean) therefore requires boundary geometry only in period dimension at least two. It still requires arithmetic realization and estimates, including in period dimension one. [Filtered comparison results](DESCENT.md#the-character-determines-the-moving-lie-system) address uniqueness and algebraicity for existing systems.

## Energy and arithmetic realization

The [character-cover theorem](ENERGY.md#the-character-cover-and-its-reduction) applies to a family of punctured planes and an integral variation of positive period dimension on the initial fiber. Its conclusion is equality of the integral and reduced stabilizers if the negative reciprocal of the energy is subharmonic, and if the reduction precision dominates the specified degree, energy and height bounds. Lean supplies the covers, short lifted paths, local Lipschitz regularity and the gradient bound. The [stationary second-variation inequality](ENERGY.md#stationary-families-on-compact-truncations) holds on compact truncations. Existence and convergence of the required stationary approximations remain open.

A [pointed arithmetic spread](REALIZATION.md#based-loops-in-a-pointed-arithmetic-spread) realizes any smooth pointed model as a fiber and gives a split classical fundamental-group sequence exact at the total group. [Filtered descent](DESCENT.md) proves uniqueness and arithmeticity results for comparisons between existing systems. Construction of the required variation on the total space remains open.

## Run the checks

The only direct library dependency is [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c5ea00351c28e24afc9f0f84379aa41082b1188f), pinned to the release matching Lean 4.30.0. With [elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh ZilberPink
```

[Audit.lean](Audit.lean) prints the target, theorem types and the key records of premises. It checks that every proof module is imported and that the transitive axioms of every declaration in those modules are among `propext`, `Classical.choice` and `Quot.sound`. It rejects custom axioms, proof holes and additional native-evaluation axioms. The last command replays the safe, nonpartial declarations of the project and its imports in a fresh Lean kernel environment. Compiler-generated partial helpers are excluded. [GitHub Actions](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml) runs both checks on Linux.

An axiom list does not count theorem parameters or facts bundled in input structures. Inspect the types as well as the output of the axiom check. See also [Lean’s reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms/).
