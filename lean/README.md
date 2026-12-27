# Lean formalization

**This library does not prove the general conjecture.** [Mathematical status](THEOREM.md) · [Manuscript and Lean scope](SCOPE.md) · [Proofs by topic](docs/README.md)

## Statement and hypotheses

- [`BKUStatement.lean`](ZilberPink/BKUStatement.lean) defines the proper-map conjecture of Baldi, Klingler and Ullmo in complex projective coordinates. It quantifies over integral lattice systems of pure weight and permits period dimension zero. The singularity test concerns the entire period image of each special subvariety.
- [`BKUMain.lean`](ZilberPink/BKUMain.lean) proves `BKU.Conjecture ↔ PairProjector.ComplexEstimate`. The [missing estimate](docs/FACTORS.md) asks for one integer bound, uniform in the point, for each fixed list of irreducible moving systems.
- [`Isolation/Theorem.lean`](ZilberPink/Isolation/Theorem.lean) proves the equivalence for [isolated points on smaller lists](docs/ISOLATION.md).
- For the two remaining arithmetic tests, see [fully moving systems](docs/MOVING-POINTS.md). For the conditional argument in the manuscript and the comparison with standard definitions, see [Scope](SCOPE.md).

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

[CheckBKU.lean](CheckBKU.lean) displays selected theorem types and their premises. [Audit.lean](Audit.lean) compares the imported project modules with the source tree and checks every project declaration. It counts distinct kernel names, checks that repeated theorem entries have matching types and traces the actual kernel dependencies, including alternative project proof terms, for forbidden axioms. This avoids relying solely on the cached axiom lists for repeated names. It rejects unsafe declarations, project axioms, proof holes and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. A fresh kernel then replays safe, nonpartial declarations throughout the import closure, including dependencies. [GitHub Actions](../.github/workflows/lean.yml) runs these checks on Linux. **A clean axiom list does not discharge mathematical hypotheses.**

## Build one result

The [topic guide](docs/README.md) links directly to the main proofs. Use it to navigate the large `ZilberPink/` directory. To find a declaration or list the files in a family, run these commands from the repository root.

```sh
git grep -n -F 'theorem conjecture_iff_isolated_estimate' -- lean/ZilberPink
git ls-files 'lean/ZilberPink/*Schneider*.lean'
```

From `lean/`, use `lake build` with a module name from this table. The umbrella import `ZilberPink` exports the whole library. To find a published module without browsing the large source directory, start with the [topic index](docs/README.md) or search for a declaration with `git grep -n transvection_pair -- ZilberPink`. For example, build the positive-period proof with `lake build ZilberPink.Geometric.Positive`.

| Result | Module |
| --- | --- |
| [Equivalence with two arithmetic tests](docs/GLOBAL-COUNTS.md) | [ZilberPink.GlobalCounts.Criterion](ZilberPink/GlobalCounts/Criterion.lean) |
| [Finiteness from transvections](docs/MONODROMY.md#finiteness-from-transvections) | [ZilberPink.Monodromy.SmallOptima](ZilberPink/Monodromy/SmallOptima.lean) |
| [Three places per simple ideal](docs/MONODROMY.md#three-places-per-simple-ideal) | [ZilberPink.Monodromy.ThreePlaces](ZilberPink/Monodromy/ThreePlaces.lean) |
| [Optimal subvarieties of positive period dimension](docs/GEOMETRIC.md) | [ZilberPink.Geometric.Positive](ZilberPink/Geometric/Positive.lean) |
| [Finite trace orbits for rational ternary ideals](docs/SPECTRA.md#dyadic-orbits-on-a-fixed-complex-line) | [ZilberPink.TernaryRigidity.Orbits](ZilberPink/TernaryRigidity/Orbits.lean) |
| [Geometric transport at a generic parameter](docs/TUBES.md#geometric-transport-at-a-generic-parameter) | [ZilberPink.FamilyComparison.Comparison](ZilberPink/FamilyComparison/Comparison.lean) |
| [Integral Betti inclusion and the remaining test](docs/TUBES.md#which-betti-inclusions-remain) | [ZilberPink.FamilyComparison.Residual](ZilberPink/FamilyComparison/Residual.lean) |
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

Publish one reviewed commit per mathematical milestone. Examples include proving a case of the conjecture, removing a hypothesis in a main reduction, or correcting a material error. Group supporting lemmas and documentation with that result. Keep experiments in `scratch/` and exclude build products. Before publishing, state the open premises, check the build and axiom audit, and replay the proofs in a fresh kernel.

The [manuscript](../README.md#provenance) and the formalization were developed with OpenAI’s Codex.
