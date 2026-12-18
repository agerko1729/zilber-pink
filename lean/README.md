# Lean formalization

**Partial. The general Zilber–Pink claim for integral variations has no unconditional Lean proof here.** The project separates a proposed geometric statement, a checked implication with explicit premises and unconditional special cases. OpenAI’s Codex was used to write and check the files.

## Statement and hypotheses

Start with the [period-image guide](QUOTIENT.md) and [QuotientFiniteness.lean](ZilberPink/QuotientFiniteness.lean). `TorsionFreeFiniteness` uses a singularity test in local coordinates on the closure of the period image. Its [low-rank cases](ZilberPink/PeriodClosure.lean) are proved. The general implication `torsionFreeFiniteness_of_inputs` requires the three kinds of input listed in `ClosureInputs`.

A second formulation is in [Conjecture.lean](ZilberPink/Conjecture.lean). `ZilberPink.Coordinates.StrongFiniteness` is a **definition of a proposition**. It uses a strengthened closed-input formulation of [Baldi–Klingler–Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). See the [mathematical scope](SCOPE.md) for the conventions and the missing comparison with the usual geometric objects.

[ImageConclusion.lean](ZilberPink/ImageConclusion.lean) states the two conclusions using parallel transport of point groups and maximal ranks of holomorphic flag germs. [SmoothImage](ZilberPink/SmoothImage.lean) proves its **equivalence** with the coordinate conclusion in each reference fiber on every smooth irreducible base. No extra conditions on the subvarieties are needed. The [period map modulo monodromy](ZilberPink/PeriodQuotient.lean) also admits [larger quotient groups](ZilberPink/ChosenQuotient.lean). The [polarized quotient](ZilberPink/PolarizedQuotient.lean) is Hausdorff for integral isometries. The [conclusion in a chosen quotient](ZilberPink/ChosenConclusion.lean) treats a test subset with proper Zariski closed inverse image. For a torsion-free group of integral isometries, [open quotient charts](ZilberPink/PolarizedSlice.lean) and [holomorphic transitions](ZilberPink/PolarizedTransitions.lean) give an intrinsic test of regularity on the topological closure of the image. The identification with the usual reduced analytic image in the Mumford–Tate quotient is open in general.

[`strongFiniteness_of_restrictedFamilies`](ZilberPink/ComparisonLoci.lean) isolates two sufficient premises that refer to the given variation. Its transported containment loci must be Zariski closed. For a fixed closed input $A$, [`imageConclusion_of_comparisonLoci`](ZilberPink/ComparisonLoci.lean) needs a comparison family only for members $Y$ of a **finite list**. Take the whole base and the irreducible components of $A$, then keep only those $Y$ with a point where the orbit dimension is at least two below $a(Y)$. The other members have finite optima by the [orbit spread bound](ZilberPink/OrbitSpread.lean).

A second implication is [`strongFiniteness_of_comparisonInputs`](ZilberPink/ComparisonInputs.lean). For a **single variation** on a smooth irreducible base, `imageConclusion_of_comparison_families` proves both conclusions for every closed test input given two hypotheses.

1. In weight zero, the [images of invariant selections of bounded integral classes are Zariski closed](ZilberPink/ClassAlgebraicity.lean). This is equivalent to `HasBoundedComponents`. The sharper theorem `imageConclusion_of_tensor_components` only requires this property for the weight-zero tensor variations associated to the given variation.
2. For this variation each irreducible input admits an [arithmetic comparison family](ZilberPink/ComparisonFamilies.lean). The estimates are on an auxiliary arithmetic model of a power of the family.

The [algebraicity guide](ALGEBRAICITY.md) proves the first input on smooth projective bases and gives a sufficient condition at the missing boundary of a quasi-projective base. **Neither input is proved in full generality.** The [§8 guide](COMPARISON.md) specifies the required graph comparisons and the substantial size hypotheses. The [cost audit](ZilberPink/GraphCostAudit.lean) shows that they already force eventual strict enlargement without increasing the defect on every growing arithmetic sequence passing the component test. [On curve inputs](ZilberPink/GraphCurve.lean) existence of such estimates for some costs is **equivalent** to finiteness and arithmetic descent of the optima. The §§2–7 results do not yet construct the comparisons.

There is a shorter route if the finiteness of the optima on the base and on the test input is known. On a smooth base, the [§9 proof](GEOMETRY.md) derives both local dimension inequalities from Zariski closedness of the transported containment loci alone. [`imageConclusion_of_finite_optima`](ZilberPink/ComparisonInputs.lean) uses that closedness and the two finiteness results. Earlier reductions involving analytic branches, dominating models or abstract costs are described in [SCOPE](SCOPE.md).

## Results without the general comparison hypotheses

- For every variation in this model, the [period rank](ZilberPink/PeriodRank.lean) is attained and [does not exceed the domain dimension](ZilberPink/PeriodDomain.lean) or [the dimension of the source](ZilberPink/PeriodDimension.lean), even on a singular base. If the period and domain dimensions of the base coincide, the numerical atypical locus is empty.
- The [lattice covering](ZilberPink/LatticeCover.lean) and the [equivalent statement with local horizontal frames](ZilberPink/LocalLattice.lean) use Mathlib’s topology on bundles and ordinary parallel transport. [Monodromy](ZilberPink/PathContinuation.lean) normalizes the point group at a point of maximal group dimension on a smooth base.
- For any subvariety of an irreducible base, [the rank of the marked period image](ZilberPink/ImageRank.lean) equals the period dimension defined using plots. [ProjectivePaths](ZilberPink/ProjectivePaths.lean) proves path connectedness even for nonempty Zariski opens of singular irreducible subvarieties.
- A [holomorphic flag germ in the real point-group orbit](ZilberPink/RealOrbitGerm.lean) attains the complex orbit rank. The [real infinitesimal orbit rank](ZilberPink/RealOrbit.lean) is twice this number.
- [SmoothRanks](ZilberPink/SmoothRanks.lean) proves joint attainment of all three maxima on a Zariski dense set of regular points of each subvariety of a smooth base. [SmoothPeriod](ZilberPink/SmoothPeriod.lean) computes the period dimension from any relative open germ, including at a singular point.
- The entire coordinate conclusion holds for [constant variations](ZilberPink/Constant.lean) and [single Hodge types](ZilberPink/TateType.lean), including rank one.
- [SmoothNumerical](ZilberPink/SmoothNumerical.lean) proves **emptiness of the numerical atypical class** in ranks at most three, in any dimension on a smooth base. With zero period rank both conclusions hold in every lattice rank and dimension.
- **[In the chosen quotient](ZilberPink/PeriodClosure.lean), both atypical classes are empty** for a torsion-free group of integral isometries containing monodromy, in ranks at most three or at period dimension zero. [Domain dimension at most one](ZilberPink/DomainSlice.lean) suffices in any rank when the group preserves the generic group. No image model, arithmetic comparison or base compactness is assumed.
- [For a prescribed quotient test](ZilberPink/SaturatedConclusion.lean) with proper Zariski closed preimage, both conclusions hold in ranks at most three on every smooth irreducible base, for any rational subgroup containing monodromy. At period rank at most one the combined conclusion adds no finiteness hypothesis to the numerical one.
- **[On smooth irreducible projective bases](ZilberPink/ProjectiveFiniteness.lean) of any dimension**, both conclusions hold for every Zariski closed input in ranks at most three, or when the pointwise orbit dimensions differ by at most one.
- **[In ranks at most three](ZilberPink/SmoothCurves.lean), on every smooth irreducible curve, both conclusions hold for every closed input.** No restriction on monodromy, compactness or period rank is imposed. This also gives the statement by paths and germs. [AffineLine](ZilberPink/AffineLine.lean) includes a concrete model for the line minus finitely many points.
- In every rank, Lean proves [local holomorphic equations](ZilberPink/AnalyticTransport.lean) for the transported containment locus along every plot, and [in ambient charts](ZilberPink/AnalyticZeroSet.lean) on smooth bases. These test finitely many local copies of a single reference [integral tensor](ZilberPink/Detector.lean). [Chow’s theorem](ZilberPink/AnalyticConeChow.lean) gives [Zariski closedness](ZilberPink/ProjectiveClasses.lean) in every rank on smooth projective bases. [Boundary equations](ZilberPink/BoundaryAlgebraicity.lean) characterize the remaining algebraicity question on noncompact bases.

[LowDomainOptima](ZilberPink/LowDomainOptima.lean) proves **finiteness of the optimal subvarieties** for every closed input on any irreducible base in the coordinate model with $a(S)\le 1$, including all ranks up to three. They are precisely the irreducible components of the input. On a stable model they are defined over the algebraic numbers whenever the input is. This result requires neither smoothness nor analytic covers. On a smooth base with closed transported loci, [`imageConclusion_domain_le_one`](ZilberPink/ComparisonInputs.lean) proves the two conclusions in arbitrary base dimension.

[CurveCriterion](ZilberPink/CurveCriterion.lean) gives an exact test in **every rank** on every smooth irreducible curve. For each closed input, both conclusions hold if and only if there are finitely many points where the orbit dimension drops by at least two from the base maximum. **Finiteness of these points in general is open here.** The equivalence also holds on a possibly singular base of dimension at most one with a connected analytic plot cover.

[CurveOptima](ZilberPink/CurveOptima.lean) identifies the optima of the whole smooth curve in every rank. They are the curve itself and exactly the numerical exceptions. For any closed input the two conclusions together are equivalent to finiteness of the optima of the whole curve. One comparison family on that curve thus suffices, without any bounded class hypothesis.

[OrbitSpread](ZilberPink/OrbitSpread.lean) proves that on a closed input in any dimension the optima are exactly its components if the pointwise orbit dimensions differ by at most one within each component. With this bound on the entire base, smoothness and closed transported loci also give both conclusions and an empty numerical class.

[GraphSpread](ZilberPink/GraphSpread.lean) proves the restricted graph hypotheses on arithmetic inputs with this bound. [IdentityFamily](ZilberPink/IdentityFamily.lean) constructs comparison families whenever graph estimates already hold on the original smooth arithmetic model. [PointComparison](ZilberPink/PointComparison.lean) treats every point on any smooth base. This gives comparison families on every irreducible input of a smooth stable curve in ranks at most three.

[CountableOptima](ZilberPink/CountableOptima.lean) gives countability of the optima in all ranks on smooth curves, including every finitely punctured affine line.

On a smooth base Lean compares [nested generic point groups by parallel transport](ZilberPink/SmoothGroupPath.lean), proves [strict decrease of domain dimension](ZilberPink/SmoothOrbit.lean) for proper special inclusions and identifies [special components](ZilberPink/SmoothSpecial.lean). The reduction to spaces of bounded integral classes [constructs the weight-zero variation](ZilberPink/TwistVariation.lean) and [proves the image formula](ZilberPink/AlgebraicTransport.lean).

A separate [equivalence](ZilberPink/SmoothSpecial.lean) asks for a bound on the size of integral line detectors for the maximal loci. The bound can depend on the base, variation and closed input. On a smooth base with the bounded class theorem it is equivalent to the conclusion. For [smooth projective bases](ZilberPink/ProjectiveClasses.lean) this equivalence has no bounded-class hypothesis. **The uniform bound is open here.**

Lean also proves [incidence recovery](ZilberPink/IncidenceRecovery.lean) and [Northcott finiteness](ZilberPink/HeightCost.lean) for a given presentation. Bounds on polynomial degree, field degree and normalized projective coefficient height permit only finitely many distinct loci. The degree and height estimates needed in the geometric application are open here.

[GenericImmersion](ZilberPink/GenericImmersion.lean) constructs a full-dimensional holomorphic parametrization around each point of a nonempty Zariski open of any irreducible subvariety. [PatchComparison](ZilberPink/PatchComparison.lean) uses it in the **conditional** arithmetic descent argument. [Algebraicity of the tensor loci](ZilberPink/TensorMarkedDescent.lean) suffices for marked descent. [On an arithmetic envelope of dimension at most one](ZilberPink/CurveSheet.lean), even this algebraicity premise drops out. The required arithmetic comparison representatives remain unconstructed in general. In [one constant rank-two example on the affine line](ZilberPink/AffineObstruction.lean) **no** choice of ordinary graph works, even over the envelope of a nonarithmetic point. The narrower graph conditions in the proof skip this case and hold for that example.

The [scope guide](SCOPE.md) includes the other cases and maps the proofs and unproved inputs to the manuscript.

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
