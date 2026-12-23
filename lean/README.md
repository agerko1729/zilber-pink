# Lean formalization

**The general case is open.** [Mathematical status](THEOREM.md) · [Manuscript and Lean scope](SCOPE.md) · [Proofs by topic](docs/README.md)

## Statement and hypotheses

- [`BKUStatement.lean`](ZilberPink/BKUStatement.lean) defines the proper-map conjecture of Baldi, Klingler and Ullmo in complex projective coordinates. It quantifies over integral lattice systems of pure weight and permits period dimension zero. The singularity test concerns the entire period image of each special subvariety.
- [`BKUMain.lean`](ZilberPink/BKUMain.lean) proves `BKU.Conjecture ↔ PairProjector.ComplexEstimate`. The [missing estimate](docs/FACTORS.md) asks for one integer bound, uniform in the point, for each fixed list of irreducible moving systems.
- The [algebraic formulation](docs/SHEAVES.md#algebraic-period-factorizations) also requires existence of dominant period models. The [manuscript route](docs/ARITHMETIC.md) needs separate arithmetic hypotheses. Lean refutes an earlier, stronger hypothesis.

## Build one result

From `lean/`, use `lake build` with a module name from this table. The umbrella import `ZilberPink` exports the whole library. When a short helper has moved, use the [topic index](docs/README.md) or search for its declaration name with `git grep`.

| Result | Module |
| --- | --- |
| [Elliptic sums on punctured lines](docs/RATIONAL-CURVES.md#elliptic-variations-on-a-punctured-line) | `ZilberPink.RationalCurves.Line` |
| [Rational three-dimensional moving ideals](docs/RATIONAL-CURVES.md#variations-of-arbitrary-rank) | `ZilberPink.RationalCurves.Ideals` |
| [Remaining tests on a punctured line](docs/COUNTING.md#what-remains-on-a-punctured-line) | `ZilberPink.RationalCurves.ShortLists` |
| [Counts and finiteness for divisors](docs/SECTIONS.md) | `ZilberPink.Slicing.Applications` |
| [One curve preserving the generic group and monodromy Lie algebra](docs/SECTIONS.md#curves-through-a-prescribed-point) | `ZilberPink.FlagJets.Pointed` |
| [Lie projector at arbitrary centers in ternary systems](docs/FIELD.md#projectors-at-arbitrary-centers) | `ZilberPink.Recenter.Projectors` |
| [Descent of the moving adjoint on a single curve](docs/SECTIONS.md#comparing-the-jets-at-different-points) | `ZilberPink.Recenter.Curves` |
| [Simultaneous comparison of flag jets and structure constants](docs/SECTIONS.md#comparing-the-jets-at-different-points) | `ZilberPink.Recenter.Samples` |
| [Arithmeticity of normalized flag jets](docs/SECTIONS.md#what-the-jets-say-about-descent) | `ZilberPink.FlagJets.Arithmetic` |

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

Group changes around a proved result, a correction or a substantial improvement to verification. Keep intermediate sketches, generated logs and build products out of the repository. Preserve counterexamples that rule out proposed reductions. Report new theorems with their hypotheses and remaining gaps.

The [manuscript](../README.md#provenance) and the formalization were developed with OpenAI’s Codex.
