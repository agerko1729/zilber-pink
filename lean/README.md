# Lean formalization

**This library does not prove the general conjecture.** [Mathematical status](THEOREM.md) · [Manuscript and Lean scope](SCOPE.md) · [Proofs by topic](docs/README.md)

## Statement and hypotheses

- [`BKUStatement.lean`](ZilberPink/BKUStatement.lean) defines the proper-map conjecture of Baldi, Klingler and Ullmo in complex projective coordinates. It quantifies over integral lattice systems of pure weight and permits period dimension zero. The singularity test concerns the entire period image of each special subvariety.
- [`BKUMain.lean`](ZilberPink/BKUMain.lean) proves `BKU.Conjecture ↔ PairProjector.ComplexEstimate`. The [missing estimate](docs/FACTORS.md) asks for one integer bound, uniform in the point, for each fixed list of irreducible moving systems.
- [`Isolation/Theorem.lean`](ZilberPink/Isolation/Theorem.lean) proves the equivalence for [isolated points on smaller lists](docs/ISOLATION.md).
- [Conjugation and the remaining arithmetic tests](docs/CONJUGATION.md) distinguish unconditional orbit dimension comparisons from the open denominator bound. The [criterion](ZilberPink/ModelConjugation/Criterion.lean) states exactly which systems still require a conjugation test.
- [Moving periods](docs/MOVING-PERIODS.md) covers emptiness when the moving orbit is filled, [very general sections](docs/MOVING-PERIODS.md#sections-of-arbitrary-dimension), elliptic comparisons in moving codimension one and the [equivalent tests on a whole base](ZilberPink/MovingPeriods/Criterion.lean).
- The [algebraic formulation](docs/SHEAVES.md#algebraic-period-factorizations) also requires existence of dominant period models. The [manuscript route](docs/ARITHMETIC.md) needs separate arithmetic hypotheses. Lean refutes an earlier, stronger hypothesis.

Most files in `ZilberPink/` carry proofs used by other modules. To find a declaration or list the files in a family, run these commands from the repository root.

```sh
git grep -n -F 'theorem conjecture_iff_isolated_estimate' -- lean/ZilberPink
git ls-files 'lean/ZilberPink/*Schneider*.lean'
```

## Build one result

From `lean/`, use `lake build` with a module name from this table. The umbrella import `ZilberPink` exports the whole library. For example, build the positive-period proof with `lake build ZilberPink.Geometric.Positive`.

| Result | Module |
| --- | --- |
| [Moving periods and very general sections](docs/MOVING-PERIODS.md) | [Emptiness](ZilberPink/MovingPeriods/Regularity.lean) · [Point estimates](ZilberPink/MovingPeriods/Criterion.lean) · [Curves](ZilberPink/GeneralSections/Finiteness.lean) · [Higher dimensions](ZilberPink/GeneralSections/Higher.lean) |
| [Geometry of optimal subvarieties](docs/GEOMETRIC.md) | [Period-zero criterion](ZilberPink/Geometric/PeriodZero.lean) · [Positive periods](ZilberPink/Geometric/Positive.lean) · [Families](ZilberPink/Geometric/Families.lean) · [Centralizer test](ZilberPink/Geometric/Centralizer.lean) |
| [Arithmetic criterion for Legendre powers](docs/MODULAR-INDICES.md) | [One bounded pair](ZilberPink/ModularIndices/Criterion.lean) · [Affine tests](ZilberPink/ModularIndices/Generic.lean) · [Sums of powers](ZilberPink/ModularIndices/Powers.lean) · [One algebraic relation](ZilberPink/ModularIndices/Relations.lean) |
| [Modular Mordell–Lang and Zilber–Pink with constant elliptic factors](docs/MODULAR-ORBITS.md) | [Density and finiteness](ZilberPink/ModularOrbits/Theorem.lean) · [Regular pullbacks](ZilberPink/ModularOrbits/Pullbacks.lean) · [Arithmetic fibers](ZilberPink/ModularOrbits/Fibers.lean) |
| [André–Oort and Zilber–Pink for regular pullbacks](docs/ANDRE-OORT.md) | [`ZilberPink.AndreOort.Theorem`](ZilberPink/AndreOort/Theorem.lean) · [Hecke equations](ZilberPink/AndreOort/Hecke.lean) · [Pullbacks](ZilberPink/AndreOort/Pullbacks.lean) |
| [Global counts and two open arithmetic tests](docs/GLOBAL-COUNTS.md) | [Degree bound](ZilberPink/GlobalCounts/Weights.lean) · [Equivalence](ZilberPink/GlobalCounts/Criterion.lean) · [Modular applications](ZilberPink/GlobalCounts/Modular.lean) |
| [Compact counts and bounded Weil height](docs/COMPACT-COUNTS.md) | [Compact sets](ZilberPink/CompactCounts/Meeting.lean) · [Base height](ZilberPink/CompactCounts/WeilHeight.lean) · [Modular invariants](ZilberPink/CompactCounts/Invariants.lean) |

<details>
<summary>More results and their Lean modules</summary>

| Result | Module |
| --- | --- |
| [Fields of definition and nonarithmetic atypical members](docs/TERNARY.md) | [`ZilberPink.TernaryDescent.PeriodOne`](ZilberPink/TernaryDescent/PeriodOne.lean) · [Open estimate](ZilberPink/TernaryDescent/ThreePoints.lean) · [Proved case](ZilberPink/TernaryDescent/Isotropic.lean) |
| [Dominant correspondences of smooth curves](docs/CORRESPONDENCES.md) | [`ZilberPink.Correspondences.Curves`](ZilberPink/Correspondences/Curves.lean) |
| [Descent on a finite Zariski cover](docs/SECTIONS.md#from-one-germ-to-a-finite-zariski-cover) | [`ZilberPink.FilteredLie.Gluing`](ZilberPink/FilteredLie/Gluing.lean) · [Comparison on fibers](ZilberPink/FilteredLie/Presentation.lean) · [Regularity on arcs](ZilberPink/FilteredLie/Boundary.lean) · [Betti rationality test](docs/SECTIONS.md#what-is-needed-in-the-betti-marking) |
| [Local filtered Lie connection and arithmetic transitions](docs/SECTIONS.md#local-filtered-lie-connections) | [`ZilberPink.Recenter.Descent`](ZilberPink/Recenter/Descent.lean) |
| [Monodromy bounds and the neat obstruction](docs/MONODROMY.md#consecutive-hodge-indices) | [`ZilberPink.Monodromy.Width`](ZilberPink/Monodromy/Width.lean) · [Quadratic criterion](ZilberPink/Monodromy/Quadratic.lean) |
| [Finiteness from one boundary point](docs/DENOMINATORS.md#one-boundary-point-of-a-curve-in-a-legendre-product) | [`ZilberPink.BoundaryMatch.Finiteness`](ZilberPink/BoundaryMatch/Finiteness.lean) · [Variations](ZilberPink/BoundaryMatch/Variations.lean) · [Example](ZilberPink/BoundaryMatch/Example.lean) |
| [Isolated point estimate](docs/ISOLATION.md) | [`ZilberPink.Isolation.Theorem`](ZilberPink/Isolation/Theorem.lean) |
| [Sections for maximal atypical subvarieties](docs/ISOLATION.md#including-the-singularity-test) | [`ZilberPink.Isolation.Atypical`](ZilberPink/Isolation/Atypical.lean) |
| [Finiteness with an elliptic comparison in moving orbit dimension at most two](docs/DENOMINATORS.md#moving-orbit-dimension-at-most-two) | [`ZilberPink.TernaryHeight.MovingTwo`](ZilberPink/TernaryHeight/MovingTwo.lean) |
| [Arithmetic envelopes and bounds on complex inputs](docs/DENOMINATORS.md#complex-inputs-and-arithmetic-witnesses) | [`ZilberPink.TernaryHeight.Envelopes`](ZilberPink/TernaryHeight/Envelopes.lean) |
| [Polynomial denominator bounds for split ternary systems](docs/DENOMINATORS.md#a-denominator-bound-on-arithmetic-subvarieties) | [`ZilberPink.TernaryHeight.Bounds`](ZilberPink/TernaryHeight/Bounds.lean) |
| [Finiteness with a height restriction on a complex curve](docs/DENOMINATORS.md#height-restrictions-on-a-complex-curve) | [`ZilberPink.TernaryHeight.Curves`](ZilberPink/TernaryHeight/Curves.lean) |
| [Finiteness without a cutoff for reciprocal modular projections](docs/DENOMINATORS.md#reciprocal-projections-in-three-coordinates) | [`ZilberPink.Reciprocal.Curves`](ZilberPink/Reciprocal/Curves.lean) |
| [Quartic curve with an exceptional ordinary point](docs/DENOMINATORS.md#a-nonempty-finite-set-of-exceptional-points) | [`ZilberPink.Reciprocal.Example`](ZilberPink/Reciprocal/Example.lean) |
| [Elliptic sums on punctured lines](docs/RATIONAL-CURVES.md#elliptic-variations-on-a-punctured-line) | [`ZilberPink.RationalCurves.Line`](ZilberPink/RationalCurves/Line.lean) |
| [Rational three-dimensional moving ideals](docs/RATIONAL-CURVES.md#variations-of-arbitrary-rank) | [`ZilberPink.RationalCurves.Ideals`](ZilberPink/RationalCurves/Ideals.lean) |
| [Remaining tests on a punctured line](docs/COUNTING.md#what-remains-on-a-punctured-line) | [`ZilberPink.RationalCurves.ShortLists`](ZilberPink/RationalCurves/ShortLists.lean) |
| [Counts and finiteness for divisors](docs/SECTIONS.md) | [`ZilberPink.Slicing.Applications`](ZilberPink/Slicing/Applications.lean) |
| [One curve preserving the generic group and monodromy Lie algebra](docs/SECTIONS.md#curves-through-a-prescribed-point) | [`ZilberPink.FlagJets.Pointed`](ZilberPink/FlagJets/Pointed.lean) |
| [Lie projector at arbitrary centers in ternary systems](docs/FIELD.md#projectors-at-arbitrary-centers) | [`ZilberPink.Recenter.Projectors`](ZilberPink/Recenter/Projectors.lean) |
| [Descent of the moving adjoint on a single curve](docs/SECTIONS.md#comparing-the-jets-at-different-points) | [`ZilberPink.Recenter.Curves`](ZilberPink/Recenter/Curves.lean) |
| [Simultaneous comparison of flag jets and structure constants](docs/SECTIONS.md#comparing-the-jets-at-different-points) | [`ZilberPink.Recenter.Samples`](ZilberPink/Recenter/Samples.lean) |
| [Arithmeticity of normalized flag jets](docs/SECTIONS.md#what-the-jets-say-about-descent) | [`ZilberPink.FlagJets.Arithmetic`](ZilberPink/FlagJets/Arithmetic.lean) |

</details>

## Run the checks

With [elan](https://github.com/leanprover/elan) installed, start at the repository root. Lean [4.30.0](lean-toolchain) and [Mathlib](lakefile.toml) are pinned.

```sh
cd lean
lake exe cache get
lake build ZilberPink.BKUStatement
```

To build just the main equivalence and its dependencies, run `lake build ZilberPink.BKUMain` from `lean/`. To print the definitions, proved implications and selected special cases, run the following command there. It builds the imports of the inspection script first.

```sh
lake lean CheckBKU.lean -- -DwarningAsError=true
```

To verify everything, allow several hours for a clean build.

```sh
lake build
lake env lean -DwarningAsError=true CheckBKU.lean
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh ZilberPink
```

[CheckBKU.lean](CheckBKU.lean) displays selected theorem types and their premises. [Audit.lean](Audit.lean) compares the imported project modules with the source tree and checks every project declaration. It rejects unsafe declarations, project axioms, proof holes and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. A fresh kernel then replays safe, nonpartial declarations throughout the import closure, including dependencies. [GitHub Actions](../.github/workflows/lean.yml) runs these checks on Linux. **A clean axiom list does not discharge mathematical hypotheses.**

## Repository practice

Group related work in a single reviewed commit. Publish only substantial results, necessary corrections or major improvements to verification. Keep intermediate sketches, generated logs and build products out of the repository. Preserve counterexamples that rule out proposed reductions. Report new theorems with their hypotheses and remaining gaps.

The [manuscript](../README.md#provenance) and the formalization were developed with OpenAI’s Codex.
