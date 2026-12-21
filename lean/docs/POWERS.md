# From ordinary powers to the atypical Hodge locus

[An exact power identity](ENVELOPES.md#products) bounds the change of orbit dimension under arithmetic closure independently of the exponent. The same page explains why the bound through a prescribed point does not imply total finiteness.

The [correction to the power hypothesis](ARITHMETIC.md) distinguishes finiteness on an arithmetic input from descent of its optima. Lean disproves the unrestricted comparison hypothesis and proves that `StablePowerFiniteness` is exactly the rational point test.

**The general conjecture is open in this library.** The implications below are the closest formal counterparts to the argument of §§7–9. Their hypotheses are ordinary arguments of Lean theorems. The axiom audit does not establish those hypotheses.

The [integral conjecture](../ZilberPink/IntegralZilberPink.lean) uses a [sheaf of free integral lattices](SHEAVES.md) and a filtration on its complexified stalks. It is equivalent to the [coordinate statement](../ZilberPink/ZilberPinkConjecture.lean). One [equivalent open problem](NONDENSITY.md) is a codimension bound on a nonempty open of each generically immersive base. The bound tests the case of full monodromy Lie algebra in weight zero and keeps possible interactions with constant Hodge structures.

Lean proves `integralZilberPink_of_jets : MovingJetTests → IntegralZilberPink`. **The premise is unproved.** It asks for a [moving adjoint realization](REALIZATION.md) and [interior, height and boundary estimates](../ZilberPink/MovingImmersiveTests.lean) on ordinary powers of that same realization. The [analytic geometry in period coordinates](QUOTIENT.md#period-closures-on-arbitrary-smooth-bases) holds at every domain level.

In the [jet criterion](../ZilberPink/HorizontalJetConclusion.lean), [an order-one test](JETS.md#one-order-test-for-a-drop-in-orbit-rank) suffices locally at each interior rank drop. [Sector measurements](../ZilberPink/SectorJetPowers.lean) give one way of deriving the height and boundary bounds for arithmetic optima. None of these reductions produces the required arithmetic comparisons in general.

The [measured-volume criterion](../ZilberPink/MeasuredPowerCriterion.lean) derives the [intrinsic height estimate](HEIGHT.md#height-bounds-from-measured-polynomial-lattices) from controlled growth of the measurement scale. Compact inputs need only the interior estimates. In general one also needs the stated affine and volume estimates near the boundary.

## Statement

[AtypicalLocusConjecture](../ZilberPink/AtypicalLocus.lean) formulates the finite-union conclusion of [Baldi, Klingler and Ullmo, Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=5) in the project's coordinates. A subvariety qualifies if it is special and either its period defect drops or its **entire** period image lies in the singular locus. The test in Lean is on the classical closure in the chosen connected domain quotient. There is no lower bound on period dimension. [FiniteUnion](../ZilberPink/FiniteUnion.lean) proves equivalence with finiteness of the maximal members. [ArithmeticFiniteness](../ZilberPink/ArithmeticFiniteness.lean) additionally asks for separate finiteness of the numerical class and for properness of both unions.

The [quotient guide](QUOTIENT.md) explains the remaining comparisons with ordinary analytic germs, the original level and the [extension convention of BKU §4.3](https://arxiv.org/pdf/2107.08838#page=13). The library uses explicit projective points, path transport and polarized horizontal filtrations. It does not prove a general equivalence with a sheaf-theoretic definition of a variation on a complex variety.

## Two sufficient conditions

Both [implications](../ZilberPink/AtypicalLocusReduction.lean) use [NoncompactGeometry](../ZilberPink/EAConclusion.lean). At the integral levels and in the range specified there, this requires algebraic closedness of the transported loci and a proper Zariski-closed preimage of the singular locus. [HigherPeriodGeometry](../ZilberPink/AtypicalLocusHigher.lean) restricts this requirement to period dimension at least two and is proved equivalent to it. [PeriodGeometry](../ZilberPink/PeriodGeometry.lean) proves the required geometry in every period dimension.

1. [AdjointPowerRealizations](../ZilberPink/ABZAdjoint.lean) asks for a Hodge representation of the **moving adjoint** on a cover by pullbacks of one system on a smooth arithmetic base. It also asks for finiteness of all complex optima inside arithmetic closed inputs on every ordinary external power of that system. This second requirement is a substantial finiteness problem. Only the residual range specified in the definition is tested.
2. [RealizesMoving](../ZilberPink/MRConclusion.lean) with [MeasuredPowers](../ZilberPink/ABZRealization.lean) asks for a polarized weight-zero system with the specified [loop comparison](../ZilberPink/MRCover.lean) on a finite cover, and estimates on its ordinary powers. The estimates include polynomial intrinsic height, local arithmetic comparison with sections for small detecting lines, [jet measurements](JETS.md) and [sector germs](SECTORS.md) at escaping limits. They imply finiteness and descent of the optima on the arithmetic inputs of these powers. Construction of the realizing system and proof of the estimates remain open.

[AtypicalLocusComparison](../ZilberPink/AtypicalLocusComparison.lean) gives a version of the second implication that **derives** the polynomial intrinsic-height estimate from comparisons on tensor lines and finite bands. These comparisons are themselves open in general. See the [height guide](HEIGHT.md).

The [moving-part equivalence](../ZilberPink/ABZMoving.lean) lets one test finiteness on powers of the realizing system's moving adjoint instead. It transfers finiteness and makes no assertion about equality or descent of the two lists of optima. The alternative [full Lie algebra criterion](PERIOD.md) asks for realization of more systems. A representation can detect a finite center that the adjoint loses.

## Why the parameter can be omitted

Use the source defect $e(Z)=a(Z)-\dim Z$, where $a$ is generic domain dimension. The period defect for numerical atypicality is $a-p$, with $p$ the period dimension. For the general optimality method see [Habegger and Pila](https://arxiv.org/abs/1409.0771) and [Barroero and Dill, Lemma 8.3 and §10](https://arxiv.org/pdf/2103.07422v4#page=32). The argument here works with a **pulled-back variation** under an arbitrary regular map $f$ to a smooth target. Write $I(Z)=\overline{f(Z)}$ for the Zariski closure. The domain dimension on $Z$ equals the target domain dimension on $I(Z)$.

Fix an irreducible closed input $Y$. For every $Z\subseteq Y$ meeting the complement of a fixed exceptional set, and for every target subvariety $I(Z)\subseteq C\subseteq I(Y)$, there is a subvariety $Z\subseteq W\subseteq Y$ such that

$$
I(W)\subseteq C,\qquad
\dim W-\dim Z\ge \dim C-\dim I(Z).
$$

The [inverse-image dimension estimate](../ZilberPink/ABXInverse.lean) gives the lower bound for $\dim W$. A [generic upper bound](../ZilberPink/ABYDimension.lean) for $\dim Z-\dim I(Z)$ follows from rank-nullity in local holomorphic coordinates. Together they show that the [closure of the union of all failures](../ZilberPink/ABZExceptional.lean) is a proper subset of $Y$. This intrinsic definition avoids any choice of charts over a number field. The set [descends](../ZilberPink/ABZDefined.lean) when $Y$ descends and $f$ commutes with the field actions.

If $Z$ is optimal and $C$ strictly enlarges $I(Z)$, then $W$ strictly enlarges $Z$. Optimality and monotonicity give

$$
a(C)-a(I(Z))\ge a(I(W))-a(I(Z))>\dim W-\dim Z\ge\dim C-\dim I(Z).
$$

Thus $I(Z)$ is optimal in $I(Y)$. Also $Z$ is [a component](../ZilberPink/ABZImage.lean) of $Y\cap f^{-1}(I(Z))$. Finitely many target optima give finitely many components. [Noetherian induction](../ZilberPink/ABZInduction.lean) handles the remaining optima on the exceptional set. On [arithmetic inputs](../ZilberPink/ABZArithmetic.lean) all complex subvarieties still compete.

Apply the result to the projection that forgets the parameter. On a stable base, [ABZPowers](../ZilberPink/ABZPowers.lean) proves equivalence of three finiteness tests for a fixed variation.

- Arithmetic inputs on its ordinary powers.
- Arithmetic inputs on its powers with an arbitrary smooth stable parameter.
- Arbitrary complex closed inputs on its ordinary powers.

An ordinary power is written with $\mathbb P^0$ as its initial factor. The implication to complex inputs uses the existing [incidence and fiber-power argument](COMPARISON.md). All natural-number powers are still tested.

## Numerical finiteness after a regular surjection

[`Variation.finiteOptima_iff_surjective`](../ZilberPink/SurjectiveOptima.lean)
states that an integral polarized variation has finite sets of numerical
optima for all Zariski closed inputs exactly when its pullback by a
surjective regular map between smooth irreducible models does. There
is no dimension condition on the fibers. In the reverse direction, a
[component of the incidence relation](../ZilberPink/SurjectiveLift.lean)
dominates a test variety. A multisection gives a finite covering of a
dense open of the test variety. The proof then uses finite-fiber descent
and induction on the closed complements.

[`Variation.finiteOptima_iff_dominating_models`](../ZilberPink/SurjectiveDominating.lean)
allows a different source with dense image in each closed irreducible
subvariety. That version tests the entire collection of subvarieties.
Density in the whole base alone can miss a closed input.

[`atypicalLocus_of_dominating_comparisons`](../ZilberPink/SurjectiveConjecture.lean)
permits a dominant pullback before constructing the moving realization
in each of the remaining tests on curves and in higher period dimension.
The comparison and the estimates on powers of its target are hypotheses.
Higher period geometry outside the established boundary cases is an
additional hypothesis.
