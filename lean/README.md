# Lean formalization

**This library does not prove the general conjecture.** [Mathematical status](THEOREM.md) · [Manuscript and Lean scope](SCOPE.md) · [Proofs by topic](docs/README.md)

## Statement and hypotheses

- [`BKUStatement.lean`](ZilberPink/BKUStatement.lean) defines the proper-map conjecture of Baldi, Klingler and Ullmo in complex projective coordinates. It quantifies over integral lattice systems of pure weight and permits period dimension zero. The singularity test concerns the entire period image of each special subvariety.
- [`BKUMain.lean`](ZilberPink/BKUMain.lean) proves `BKU.Conjecture ↔ PairProjector.ComplexEstimate`. The [missing estimate](docs/FACTORS.md) asks for one integer bound, uniform in the point, for each fixed list of irreducible moving systems.
- [`Isolation/Theorem.lean`](ZilberPink/Isolation/Theorem.lean) proves the equivalence for [isolated points on smaller lists](docs/ISOLATION.md).
- [Isolated points on fully moving systems](docs/MOVING-POINTS.md) gives the reduced scope of the two arithmetic tests. [Conjugation](docs/CONJUGATION.md) and [moving periods](docs/MOVING-PERIODS.md) describe additional cases and comparisons.
- [Modular sections](docs/MODULAR-SECTIONS.md) give an unconditional denominator bound on the specified $d$-dimensional inputs with $k$ Legendre slots, at points of Hodge orbit dimension at most $k-d$. The Hodge orbit dimension equals $k-d$ on a Zariski-dense set.
- [The tensor spectrum](docs/ADELIC-SPECTRUM.md) gives a comparison used in the arithmetic approach to Lemma 2.2. The comparison between the two sets of embeddings remains open.
- The [algebraic formulation](docs/SHEAVES.md#algebraic-period-factorizations) also requires existence of dominant period models. The [manuscript route](docs/ARITHMETIC.md) needs separate arithmetic hypotheses. Lean refutes an earlier, stronger hypothesis.

The [topic guide](docs/README.md) links directly to the main proofs. Use it to navigate the large `ZilberPink/` directory. To find a declaration or list the files in a family, run these commands from the repository root.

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
| [Trace readings and the height slope on a punctured line](docs/ARITHMETIC-JETS.md) | [Pointed programs](ZilberPink/ArithmeticJets/Wires.lean) · [Row matrices](ZilberPink/ArithmeticJets/Rows.lean) |
| [Global counts and two open arithmetic tests](docs/GLOBAL-COUNTS.md) | [Degree bound](ZilberPink/GlobalCounts/Weights.lean) · [Equivalence](ZilberPink/GlobalCounts/Criterion.lean) · [Modular applications](ZilberPink/GlobalCounts/Modular.lean) |
| [Compact counts and bounded Weil height](docs/COMPACT-COUNTS.md) | [Compact sets](ZilberPink/CompactCounts/Meeting.lean) · [Base height](ZilberPink/CompactCounts/WeilHeight.lean) · [Modular invariants](ZilberPink/CompactCounts/Invariants.lean) |

See the [topic index](docs/README.md) for other results and their modules.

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
