# Lean formalization

**Partial. The general Zilber–Pink claim for integral variations has no unconditional Lean proof here.** The project separates a proposed geometric statement, a checked implication with explicit premises and unconditional special cases. OpenAI’s Codex was used to write and check the files.

## Statement and hypotheses

Start with [Conjecture.lean](ZilberPink/Conjecture.lean). `ZilberPink.Coordinates.StrongFiniteness` is a **definition of a proposition**. It uses a strengthened closed-input formulation of [Baldi–Klingler–Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). See the [mathematical scope](SCOPE.md) for the conventions and the missing comparison with the usual geometric objects.

[ImageConclusion.lean](ZilberPink/ImageConclusion.lean) states the two conclusions using parallel transport of point groups and maximal ranks of holomorphic flag germs. With analytic covers of all irreducible subvarieties, this statement is **equivalent** to the coordinate conclusion in each reference fiber. The [period map modulo monodromy](ZilberPink/PeriodQuotient.lean) is a map of sets. Its analytic quotient and the singularity condition of the manuscript remain open here.

The main implication is [`strongFiniteness_of_comparisonInputs`](ZilberPink/ComparisonInputs.lean). For a **single variation** on a smooth irreducible base, `imageConclusion_of_comparison_families` proves both conclusions for every closed test input given three hypotheses.

1. Each irreducible subvariety admits a [connected cover by analytic plots](ZilberPink/AnalyticCover.lean). Directed overlaps are required.
2. Every weight-zero variation on the base has a [presentation of its spaces of bounded integral classes](ZilberPink/BoundedPresentation.lean). This yields Zariski closedness of the transported containment loci for the original variation.
3. For this variation each irreducible input admits an [arithmetic comparison family](ZilberPink/ComparisonFamilies.lean). The estimates are on an auxiliary arithmetic model of a power of the family.

**General existence of all three inputs remains unproved here.** The [§8 guide](COMPARISON.md) specifies the required graph comparisons and the substantial size hypotheses. The [cost audit](ZilberPink/GraphCostAudit.lean) shows that they already force eventual strict enlargement without increasing the defect on every arithmetic sequence of growing cost. The §§2–7 results do not yet construct the comparisons.

There is a shorter route if the finiteness of the optima on the base and on the test input is known. On a smooth base, the [§9 proof](GEOMETRY.md) derives both local dimension inequalities from the covers and Zariski closedness alone. [`imageConclusion_of_finite_optima`](ZilberPink/ComparisonInputs.lean) uses just these geometric hypotheses and the two finiteness results. Earlier reductions involving analytic branches, dominating models or abstract costs are described in [SCOPE](SCOPE.md).

## Results without the general comparison hypotheses

- For every variation in this model, the [period rank](ZilberPink/PeriodRank.lean) is attained and [does not exceed the domain dimension](ZilberPink/PeriodDomain.lean) or [the dimension of the source](ZilberPink/PeriodDimension.lean), even on a singular base. If the period and domain dimensions of the base coincide, the numerical atypical locus is empty.
- The [lattice covering](ZilberPink/LatticeCover.lean) and the [equivalent statement with local horizontal frames](ZilberPink/LocalLattice.lean) use Mathlib’s topology on bundles and ordinary parallel transport. [Monodromy](ZilberPink/PathContinuation.lean) normalizes the point group at a point of maximal group dimension on a smooth base.
- For any subvariety of a path-connected base, [the rank of the marked period image](ZilberPink/ImageRank.lean) equals the period dimension defined using plots. This applies even to singular subvarieties.
- A [holomorphic flag germ in the real point-group orbit](ZilberPink/RealOrbitGerm.lean) attains the complex orbit rank. The [real infinitesimal orbit rank](ZilberPink/RealOrbit.lean) is twice this number.
- [All three maxima are preserved by pullback](ZilberPink/ModelRankLift.lean) along a map regular in charts from a smooth connected model onto a subvariety, including a singular one. On a smooth base a connected analytic plot cover of the subvariety suffices for [joint attainment](ZilberPink/CoveredRanks.lean) on a Zariski dense set of regular points.
- The entire coordinate conclusion holds for [constant variations](ZilberPink/Constant.lean) and [single Hodge types](ZilberPink/TateType.lean), including rank one.
- [In ranks at most three](ZilberPink/LowRank.lean) both conclusions hold on smooth curves of positive period rank or with a connected analytic cover. On [the affine line minus any finite set](ZilberPink/AffineLine.lean) the result applies to every variation in these ranks, regardless of monodromy or period rank. [ImageCurves](ZilberPink/ImageCurves.lean) proves the formulation by paths and flag germs on these punctured lines and on smooth classically connected curves.
- In every rank, Lean proves [local holomorphic equations](ZilberPink/AnalyticTransport.lean) for the transported containment locus along every plot, and [in ambient charts](ZilberPink/AnalyticZeroSet.lean) on smooth bases. These test finitely many local copies of a single reference [integral tensor](ZilberPink/Detector.lean). It proves the required Zariski closedness for [smooth compact curves with connected analytic covers](ZilberPink/Compactification.lean), including classically connected smooth projective curves.

[LowDomainOptima](ZilberPink/LowDomainOptima.lean) proves **finiteness of the optimal subvarieties** for every closed input on any irreducible base in the coordinate model with $a(S)\le 1$, including all ranks up to three. They are precisely the irreducible components of the input. On a stable model they are defined over the algebraic numbers whenever the input is. This result requires neither smoothness nor analytic covers. On a smooth base with covers and closed transported loci, [`imageConclusion_domain_le_one`](ZilberPink/ComparisonInputs.lean) now proves the two conclusions in arbitrary base dimension.

[CurveCriterion](ZilberPink/CurveCriterion.lean) gives an exact test in **every rank** on a base of dimension at most one with a connected analytic plot cover. For each closed input, both conclusions hold if and only if there are finitely many points where the orbit dimension drops by at least two from the base maximum. **Finiteness of these points in general is open here.** No smoothness or positive period rank assumption is needed for the equivalence.

[OrbitSpread](ZilberPink/OrbitSpread.lean) proves that on a closed input in any dimension the optima are exactly its components if the pointwise orbit dimensions differ by at most one within each component. With this bound on the entire base, smoothness, the analytic covers and closed transported loci also give both conclusions and an empty numerical class.

[CountableOptima](ZilberPink/CountableOptima.lean) gives countability of the optima in all ranks on smooth curves with a connected analytic cover, including every finitely punctured affine line.

Under analytic covering hypotheses Lean compares [nested generic point groups by parallel transport](ZilberPink/GroupTransport.lean), proves [strict decrease of domain dimension](ZilberPink/GlobalOrbit.lean) for proper special inclusions and identifies [special components](ZilberPink/SpecialComponent.lean). The reduction to spaces of bounded integral classes [constructs the weight-zero variation](ZilberPink/TwistVariation.lean) and [proves the image formula](ZilberPink/AlgebraicTransport.lean).

A separate [equivalence](ZilberPink/TensorComplexity.lean) asks for a bound on the size of integral line detectors for the maximal loci. The bound can depend on the base, variation and closed input. With analytic covers and the bounded class theorem it is equivalent to the conclusion. For [classically connected smooth projective curves](ZilberPink/CurveComplexity.lean) the equivalence needs neither extra theorem. **The uniform bound is open here.**

Lean also proves [incidence recovery](ZilberPink/IncidenceRecovery.lean) and [Northcott finiteness](ZilberPink/HeightCost.lean) for a given presentation. Bounds on polynomial degree, field degree and normalized projective coefficient height permit only finitely many distinct loci. The degree and height estimates needed in the geometric application are open here.

[GenericImmersion](ZilberPink/GenericImmersion.lean) constructs a full-dimensional holomorphic parametrization around each point of a nonempty Zariski open of any irreducible subvariety. [PatchComparison](ZilberPink/PatchComparison.lean) uses it in the **conditional** arithmetic descent argument. A [constant Hodge line](ZilberPink/WeightTwoLine.lean) shows why the required comparison representatives cannot be inferred from the horizontal equations for an arbitrary comparison matrix.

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
