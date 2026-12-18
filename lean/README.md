# Lean formalization

**Partial. The general Zilber–Pink claim for integral variations has no unconditional Lean proof here.** The project separates a proposed geometric statement, a checked implication with explicit premises and unconditional special cases. OpenAI’s Codex was used to write and check the files.

## Statement and hypotheses

Start with [Conjecture.lean](ZilberPink/Conjecture.lean). `ZilberPink.Coordinates.StrongFiniteness` is a **definition of a proposition**. It uses a strengthened closed-input formulation of [Baldi–Klingler–Ullmo, Conjecture 2.5](https://doi.org/10.1007/s00222-023-01226-0). See the [mathematical scope](SCOPE.md) for the conventions and the missing comparison with the usual geometric objects.

There are two ways to read the last part of the proposed proof.

- [`Coordinates.strongFiniteness_of_obligations`](ZilberPink/Reduction.lean) takes the dimension comparisons in `Geometry` and an `AmbientReduction` for every closed input.
- [`Coordinates.strongFiniteness_of_inputs`](ZilberPink/Main.lean) derives `Geometry` from analytic covers of the subvarieties, algebraicity of certain transported point-group loci and [local data on analytic branches](ZilberPink/LocalBounds.lean). It needs the same ambient reductions. [`Coordinates.fromCover`](ZilberPink/Realization.lean) supplies some of their fields from a finite group cover and a locally closed embedding.

**Both theorems are implications.** In particular, an ambient reduction requires [tangent and size estimates](ZilberPink/Chow.lean) on a power of a family. No theorem constructs this reduction for arbitrary integral variations. The §§2–7 results do not yet give the necessary arithmetic and Hodge comparison theorems.

## Results without the general comparison hypotheses

- For every variation in this model, the [period rank](ZilberPink/PeriodRank.lean) is attained and [does not exceed the domain dimension](ZilberPink/PeriodDomain.lean). In the case of equality on the base the numerical atypical locus is empty.
- The entire coordinate conclusion holds for [constant variations](ZilberPink/Constant.lean) and [single Hodge types](ZilberPink/TateType.lean), including rank one.
- [In ranks at most three](ZilberPink/LowRank.lean) both conclusions hold on smooth curves of positive period rank or with a connected analytic cover. On [the affine line minus any finite set](ZilberPink/AffineLine.lean) the result applies to every variation in these ranks, regardless of monodromy or period rank.
- In every rank, Lean proves [local holomorphic equations](ZilberPink/AnalyticTransport.lean) for the transported containment locus using one [integral tensor](ZilberPink/Detector.lean). It proves the required Zariski closedness for [smooth compact curves with connected analytic covers](ZilberPink/Compactification.lean), including classically connected smooth projective curves.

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
