# Lean formalization

**Partial. The general Zilber–Pink claim for integral variations has no unconditional Lean proof here.** The project separates a proposed geometric statement, a checked implication with explicit premises and unconditional special cases. OpenAI’s Codex was used to write and check the files.

## Statement and hypotheses

Start with [Conjecture.lean](ZilberPink/Conjecture.lean). `ZilberPink.Coordinates.StrongFiniteness` is a **definition of a proposition**. It uses a strengthened closed-input formulation of [Baldi–Klingler–Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). See the [mathematical scope](SCOPE.md) for the conventions and the missing comparison with the usual geometric objects.

[ImageConclusion.lean](ZilberPink/ImageConclusion.lean) states the two conclusions using parallel transport of point groups and maximal ranks of holomorphic flag germs. With analytic covers of all irreducible subvarieties, this statement is **equivalent** to the coordinate conclusion in each reference fiber. The [period map modulo monodromy](ZilberPink/PeriodQuotient.lean) is a map of sets. Its analytic quotient and the singularity condition of the manuscript remain open here.

Four implications express the remaining work at different levels.

- [`Coordinates.strongFiniteness_of_obligations`](ZilberPink/Reduction.lean) takes the dimension comparisons in `Geometry` and an `AmbientReduction` for every closed input.
- [`Coordinates.strongFiniteness_of_inputs`](ZilberPink/Main.lean) derives `Geometry` from analytic covers of the subvarieties, algebraicity of certain transported point-group loci and [local data on analytic branches](ZilberPink/LocalBounds.lean). It needs the same ambient reductions. [`Coordinates.fromCover`](ZilberPink/Realization.lean) supplies some of their fields from a finite group cover and a locally closed embedding.
- [`Coordinates.strongFiniteness_of_presentations`](ZilberPink/Presentations.lean) uses dominating models, properties of the space of bounded integral classes of weight zero, branch data on the remaining strict inclusions and arithmetic reductions only on irreducible inputs.
- [`Coordinates.strongFiniteness_of_comparisonPresentations`](ZilberPink/ComparisonFamilies.lean) replaces the abstract arithmetic reduction by a finite group cover, a family, and a smooth base in projective coordinates of an auxiliary arithmetic input with its own variation. The high power must have matching loci and dimensions. The [graph estimates](ZilberPink/GraphFiniteness.lean) on that input require ordinary and finite-precision comparison data. See the [§8 proof guide](COMPARISON.md) for the logical dependencies and the open existence problems.

For a **single variation** on the smooth irreducible base, [`conclusion_of_regular_comparisons`](ZilberPink/RegularBranches.lean) uses dominating models, bounded class presentations for all weight-zero variations, comparison families for this variation and branch estimates at regular points of the smaller special subvariety. Lean proves the existence of suitable centers under the first two hypotheses.

**No theorem proves these premises in general.** In particular, an ambient reduction requires [tangent and size estimates](ZilberPink/Chow.lean) on a power of a family. The [logical audit](ZilberPink/ChowAudit.lean) shows exactly how much is being assumed. For fixed coordinates, nonnegative dimensions and a controlling cost, the estimates amount to finiteness on that power together with polynomial descriptions for the optima. [Freely chosen coordinates](ZilberPink/ArbitraryCoordinates.lean) can make even the description requirement vacuous. The §§2–7 results do not yet give the necessary arithmetic and Hodge comparison theorems.

## Results without the general comparison hypotheses

- For every variation in this model, the [period rank](ZilberPink/PeriodRank.lean) is attained and [does not exceed the domain dimension](ZilberPink/PeriodDomain.lean) or [the dimension of the source](ZilberPink/PeriodDimension.lean), even on a singular base. If the period and domain dimensions of the base coincide, the numerical atypical locus is empty.
- The [lattice covering](ZilberPink/LatticeCover.lean) and the [equivalent statement with local horizontal frames](ZilberPink/LocalLattice.lean) use Mathlib’s topology on bundles and ordinary parallel transport. [Monodromy](ZilberPink/PathContinuation.lean) normalizes the point group at a point of maximal group dimension on a smooth base.
- For any subvariety of a path-connected base, [the rank of the marked period image](ZilberPink/ImageRank.lean) equals the period dimension defined using plots. This applies even to singular subvarieties.
- A [holomorphic flag germ in the real point-group orbit](ZilberPink/RealOrbitGerm.lean) attains the complex orbit rank. The [real infinitesimal orbit rank](ZilberPink/RealOrbit.lean) is twice this number.
- [All three maxima are preserved by pullback](ZilberPink/ModelRankLift.lean) to a smooth connected model mapping onto a subvariety, including a singular one. They are [attained together](ZilberPink/JointRanks.lean) on a Zariski dense set of regular points. The existence of such models in general remains an input.
- The entire coordinate conclusion holds for [constant variations](ZilberPink/Constant.lean) and [single Hodge types](ZilberPink/TateType.lean), including rank one.
- [In ranks at most three](ZilberPink/LowRank.lean) both conclusions hold on smooth curves of positive period rank or with a connected analytic cover. On [the affine line minus any finite set](ZilberPink/AffineLine.lean) the result applies to every variation in these ranks, regardless of monodromy or period rank. [ImageCurves](ZilberPink/ImageCurves.lean) proves the formulation by paths and flag germs on these punctured lines and on smooth classically connected curves.
- In every rank, Lean proves [local holomorphic equations](ZilberPink/AnalyticTransport.lean) for the transported containment locus using one [integral tensor](ZilberPink/Detector.lean). It proves the required Zariski closedness for [smooth compact curves with connected analytic covers](ZilberPink/Compactification.lean), including classically connected smooth projective curves.

[LowDomainOptima](ZilberPink/LowDomainOptima.lean) proves **finiteness of the optimal subvarieties** for every closed input on any irreducible base in the coordinate model with $a(S)\le 1$, including all ranks up to three. They are precisely the irreducible components of the input. On a stable model they are defined over the algebraic numbers whenever the input is. This result requires neither smoothness nor analytic covers. Deducing the atypical-locus conclusion in arbitrary dimension still requires geometric hypotheses.

[CountableOptima](ZilberPink/CountableOptima.lean) proves that every closed input on a finitely punctured affine line has **at most countably many** optimal subvarieties for $a(Z)-\dim Z$ in every rank. Finiteness in arbitrary rank remains open.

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

[Audit.lean](Audit.lean) prints the target, theorem types and the key records of premises. It checks that every proof module is imported and that the transitive axioms of every declaration in those modules are among `propext`, `Classical.choice` and `Quot.sound`. It rejects custom axioms, proof holes and additional native-evaluation axioms. The last command replays the project and its imported dependencies from an empty Lean kernel environment. [GitHub Actions](https://github.com/agerko1729/zilber-pink/actions/workflows/lean.yml) runs both checks on Linux.

An axiom list does not count theorem parameters or facts bundled in input structures. Inspect the types as well as the output of the axiom check. See also [Lean’s reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms/).
