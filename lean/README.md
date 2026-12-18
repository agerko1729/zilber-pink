# Lean formalization

**Partial. The general Zilber–Pink claim for integral variations has no unconditional Lean proof here.** The project separates a proposed geometric statement, a checked implication with explicit premises and unconditional special cases. OpenAI’s Codex was used to write and check the files.

## Statement and hypotheses

Start with [Conjecture.lean](ZilberPink/Conjecture.lean). `ZilberPink.Coordinates.StrongFiniteness` is a **definition of a proposition**. It uses a strengthened closed-input formulation of [Baldi–Klingler–Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). See the [mathematical scope](SCOPE.md) for the conventions and the missing comparison with the usual geometric objects.

The main checked implication is [`Coordinates.strongFiniteness_of_obligations`](ZilberPink/Reduction.lean). Its premise requires the following for **every** variation.

1. `Geometry` supplies an equality for nested generic groups and the two local dimension inequalities of Lemma 9.2.
2. `Obligations.ambient` supplies an `AmbientReduction` for every closed input. This includes a cover, a graph, a family, joint dimension rules, bounds on components and the tangent and size estimates in [`Chow.Estimates`](ZilberPink/Chow.lean).

Neither premise has been established for general variations. The independent Lean results on traces, energy, arithmetic extension and flag weights do **not** construct this realization.

For a single Hodge type, including [rank one](ZilberPink/TateType.lean), and for [constant variations](ZilberPink/Constant.lean), the coordinate conclusion follows without either premise. The same holds [on a smooth curve](ZilberPink/Curve.lean) when the domain dimension is at most the period dimension, in particular for rank two with positive period dimension. The [statement guide](SCOPE.md) maps the other results to the paper.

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
