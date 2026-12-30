# Lean formalization

**This library does not prove the general conjecture.** [Mathematical status](THEOREM.md) · [Manuscript and Lean scope](SCOPE.md) · [Proofs by topic](docs/README.md)

## Statement and hypotheses

[The classical formulation](docs/CLASSICAL.md) starts with an unmarked filtered lattice. Lean proves it equivalent to the coordinate statement below. [The rational tensor description](docs/HODGE-CLASSES.md) identifies the point Mumford–Tate group and special subvarieties.

- [`BKUStatement.lean`](ZilberPink/BKUStatement.lean) defines the proper-map conjecture of Baldi, Klingler and Ullmo in complex projective coordinates. It quantifies over integral lattice systems of pure weight and permits period dimension zero. The singularity clause requires the entire image of the special subvariety to lie in the singular locus of the whole period image.
- [Independence from the presentation](docs/SHEAVES.md#independence-from-the-lattice-presentation) includes the singularity test. An isomorphism of filtered lattice sheaves conjugates the level by its matrix at the reference point.
- [`HodgeTensors/Members.lean`](ZilberPink/HodgeTensors/Members.lean) proves equivalence with [one open estimate](THEOREM.md#one-open-estimate-on-selected-conjugates) on isolated points of moving bases. Only selected conjugates need short lines in the fourth tensor power.
- [`BKUMain.lean`](ZilberPink/BKUMain.lean) proves `BKU.Conjecture ↔ PairProjector.ComplexEstimate`. The [missing estimate](docs/FACTORS.md) asks for one integer bound, uniform in the point, for each fixed list of irreducible moving systems.
- [`Isolation/PairEstimates.lean`](ZilberPink/Isolation/PairEstimates.lean) proves `BKU.Conjecture ↔ IsolatedPairArithmetic`. The [two arithmetic hypotheses](docs/ISOLATION.md#two-arithmetic-estimates) concern conjugation and growth with field degree. The [residual criterion](docs/ISOLATION.md#residual-estimates) proves parts of these assertions. Both remain open in general.
- In the [rational three-dimensional ideal case](docs/TERNARY.md#bases-of-any-period-dimension), only the estimate on arithmetic bases remains. [Scope](SCOPE.md) distinguishes the Lean results from the conditional manuscript and records the limits of the classical formulation.

## Run the checks

With [elan](https://github.com/leanprover/elan) installed, start at the repository root. Lean [4.30.0](lean-toolchain) and [Mathlib](lakefile.toml) are pinned.

```sh
cd lean
lake exe cache get
lake build ZilberPink.PureVariations.Statement
```

This builds the [classical statement](ZilberPink/PureVariations/Statement.lean) and its equivalence to the coordinate conjecture. CI limits this entry point to 650 project modules, excluding Mathlib and its dependencies. To inspect the two formulations and the two clauses of atypicality, run this in a POSIX shell.

```sh
printf '%s\n' 'import ZilberPink.PureVariations.Statement' \
  '#print ZilberPink.Coordinates.PureVariations.Conjecture' \
  '#check ZilberPink.Coordinates.PureVariations.conjecture_iff_bku' \
  '#print ZilberPink.Coordinates.BKU.Conjecture' \
  '#print ZilberPink.Coordinates.BKU.atypical' | lake env lean --stdin
```

For the coordinate statement alone, run `lake build ZilberPink.BKUStatement`. To build the coordinate reduction to the projector estimate, run `lake build ZilberPink.BKUMain` from `lean/`. For the short tensor criterion alone, use `lake build ZilberPink.HodgeTensors.Members`. To print the definitions, proved implications and selected special cases, run the following command there. It builds the imports of the inspection script first.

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

[CheckBKU.lean](CheckBKU.lean) displays selected theorem types and their premises. [Audit.lean](Audit.lean) compares the imported project modules with the source tree and checks every project declaration. It counts distinct kernel names, checks that repeated theorem entries have matching types and traces the actual kernel dependencies, including alternative project proof terms, for forbidden axioms. This avoids relying solely on the cached axiom lists for repeated names. It rejects unsafe declarations, project axioms, proof holes and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. A fresh kernel then replays safe, nonpartial declarations throughout the import closure, including dependencies. [GitHub Actions](../.github/workflows/lean.yml) runs these checks on Linux. **A clean axiom list does not discharge mathematical hypotheses.**

## Build one result

From `lean/`, run `lake build` followed by a module name from the table. The umbrella import `ZilberPink` exports the entire library. For more results, use the [topic guide](docs/README.md) or search the sources.

```sh
git grep -n -F 'theorem denominator_of_losing_pairs' -- ZilberPink
lake build ZilberPink.HodgeHeight.Pairs
```

| Result | Module |
| --- | --- |
| [Two arithmetic tests on isolated points](docs/ISOLATION.md#two-arithmetic-estimates) | [ZilberPink.Isolation.PairEstimates](ZilberPink/Isolation/PairEstimates.lean) |
| [Rational Hodge summand on a closed fiber](docs/REALIZATION.md#realization-on-a-closed-fiber) | [ZilberPink.TernaryComparison.Realization](ZilberPink/TernaryComparison/Realization.lean) |
| [Rank four with a split form or invariant subspace](docs/MONODROMY.md#rank-four) | [ZilberPink.Monodromy.RankFour](ZilberPink/Monodromy/RankFour.lean) |
| [Arithmetic criteria for ternary ideals](docs/TERNARY.md#bases-of-any-period-dimension) | [ZilberPink.TernaryComparison.PointTests](ZilberPink/TernaryComparison/PointTests.lean) |
| [Finiteness from transvections](docs/MONODROMY.md#finiteness-from-transvections) | [ZilberPink.Monodromy.SmallOptima](ZilberPink/Monodromy/SmallOptima.lean) |
| [Three places per simple ideal](docs/MONODROMY.md#three-places-per-simple-ideal) | [ZilberPink.Monodromy.ThreePlaces](ZilberPink/Monodromy/ThreePlaces.lean) |
| [Optimal subvarieties of positive period dimension](docs/GEOMETRIC.md) | [ZilberPink.Geometric.Positive](ZilberPink/Geometric/Positive.lean) |
| [Finite trace orbits for rational ternary ideals](docs/SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line) | [ZilberPink.TernaryRigidity.Orbits](ZilberPink/TernaryRigidity/Orbits.lean) |
| [Geometric transport at a generic parameter](docs/TUBES.md#geometric-transport-at-a-generic-parameter) | [ZilberPink.FamilyComparison.Comparison](ZilberPink/FamilyComparison/Comparison.lean) |
| [Integral Betti inclusion and the remaining test](docs/TUBES.md#which-betti-inclusions-remain) | [ZilberPink.FamilyComparison.Residual](ZilberPink/FamilyComparison/Residual.lean) |
| [Common cusp in a modular power](docs/DENOMINATORS.md#a-common-cusp-in-any-modular-power) | [ZilberPink.ModularCusp.Shifts](ZilberPink/ModularCusp/Shifts.lean) |
| [Two poles with a CM limit in a modular triple](docs/DENOMINATORS.md#two-poles-and-a-cm-limit) | [ZilberPink.BoundaryMatch.DoublePole](ZilberPink/BoundaryMatch/DoublePole.lean) |
| [Finiteness from meridian powers](docs/TERNARY.md#finiteness-from-meridian-powers) | [ZilberPink.TernaryComparison.UnipotentCovers](ZilberPink/TernaryComparison/UnipotentCovers.lean) |
| [One or two marked fibers and the Hodge Lie projector](docs/TERNARY.md#arithmetic-invariance-of-the-point-projector) | [ZilberPink.TernaryComparison.MarkedPoints](ZilberPink/TernaryComparison/MarkedPoints.lean) |
| [Denominators on the three-punctured sphere](docs/TERNARY.md#arithmetic-bases-of-period-dimension-at-most-one) | [ZilberPink.TernaryComparison.Denominators](ZilberPink/TernaryComparison/Denominators.lean) |
| [Generic Hodge comparison and marking fields](docs/COVERS.md#one-reference-group-for-all-algebraic-marks) | [ZilberPink.ArithmeticTransport.PrincipalLevel](ZilberPink/ArithmeticTransport/PrincipalLevel.lean) |
| [Integral fiber actions](docs/COVERS.md#arithmetic-actions-in-the-original-integral-lattice) | [ZilberPink.ArithmeticTransport.FiberActions](ZilberPink/ArithmeticTransport/FiberActions.lean) |
| [Arithmetic transport over one number field](docs/TUBES.md#arithmetic-transport-over-one-number-field) | [ZilberPink.ArithmeticTransport.Comparison](ZilberPink/ArithmeticTransport/Comparison.lean) |
| [Reduction to trace tests on exceptional lines](docs/TUBES.md#what-remains-for-the-full-trace-action) | [ZilberPink.ArithmeticTransport.Restriction](ZilberPink/ArithmeticTransport/Restriction.lean) |
| [Conditional midpoint comparison in Appendix A](docs/MATRIX-VOLUMES.md) | [ZilberPink.Spectrum.Heat.Comparison](ZilberPink/Spectrum/Heat/Comparison.lean) |

## Repository practice

Publish proof changes only after a substantive mathematical advance or correction. Batch related results into a single reviewed commit. Examples include proving a case of the conjecture, removing a hypothesis in a main reduction, or correcting a material error. Group supporting lemmas and documentation with that result. Keep experiments in `scratch/` and exclude build products. Before publishing, state the open premises, check the build and axiom audit, and replay the proofs in a fresh kernel.

The [manuscript](../README.md#provenance) and the formalization were developed with OpenAI’s Codex.
