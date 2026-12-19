# Integral lattices and analytic period spaces

Start with [IntegralZilberPink](ZilberPink/IntegralZilberPink.lean). The conjecture is a proposition. The proofs establish [equivalent statements and unconditional special cases](NONDENSITY.md). **The unrestricted proposition has no proof here.**

## The local system

A [StalkVariation](ZilberPink/StalkVariation.lean) uses a Mathlib sheaf of abelian groups on the classical point space of a complex projective model. Its lattice has finite free integral rank $r$. A marking consists of $r$ local sections forming a basis at every stalk of an open set. One such open is chosen at each point.

The [local system equivalence](ZilberPink/IntegralLocalSystem.lean) checks this description against the following condition. Locally, on **every** smaller open, sections are exactly locally constant functions to $\mathbb Z^r$ under additive identifications commuting with restriction. The proof works for disconnected opens. The [change matrices](ZilberPink/IntegralSheafOverlap.lean) are locally constant by equality of germs and finiteness of the basis.

Conversely, [a cocycle gives a sheaf](ZilberPink/IntegralSheafCocycle.lean). Its sections satisfy the local parallel transport rule. Evaluation detects equality of their germs. Applying this construction to a marked sheaf gives back the original sheaf up to a [natural isomorphism](ZilberPink/IntegralSheafIso.lean) on all opens.

## Filtration and connection

The filtration subspaces live on the actual [complexified stalks](ZilberPink/IntegralSheafComplex.lean) $\mathbb C\otimes_{\mathbb Z}\mathcal L_x$. The flat form has constant rational matrices in the markings. A weight and the first indices of a basis specify the Hodge type. Each fiber must admit a pure polarized splitting inducing the specified steps. There is no holomorphicity condition on that splitting.

In one local chart at each point the two tests apply to [holomorphic germs](ZilberPink/StalkSectionData.lean).

* Every element of $F_x^p$ extends to a section of $F^p$.
* For every such local section, its derivative in any direction belongs to $F_x^{p-1}$ in the flat marking.

Extending an adapted basis gives a common holomorphic frame of all steps near the center. Conversely, the product rule in the inverse frame gives transversality for arbitrary sections. The [equivalence](ZilberPink/FiltrationTransversality.lean) includes the case of repeated Hodge indices. Factoring analytic plots through the chart gives the original [atlas condition](ZilberPink/SheafHodgeVariation.lean).

## Choices and scope

[SheafHodgeInverse](ZilberPink/SheafHodgeInverse.lean) recovers all the original atlas data. [StalkVariationInverse](ZilberPink/StalkVariationInverse.lean) recovers the filtration and the form on the complexified stalks. With the markings fixed, all splitting choices give the same [groups](ZilberPink/StalkSplittingGroups.lean), [levels](ZilberPink/StalkSplittingLevels.lean), [period map and singular locus](ZilberPink/StalkSplittingImage.lean), and [atypical subvarieties](ZilberPink/StalkSplittingLocus.lean) at a fixed domain level.

The construction uses the coordinate model of the base, a fixed Hodge type, and marked trivializations. The connection condition is evaluated in germs. The library does not construct an equivalence of categories with filtered analytic vector bundles on arbitrary ringed spaces. For the comparison of the **output** with the reduced algebraic period image, see [Scope](SCOPE.md#comparison-still-needed).

## Functions on period closures

The [analytic statement](ZilberPink/AnalyticZilberPink.lean) uses a Mathlib sheaf on the input and on each period closure. Lean proves `AnalyticZilberPink ↔ IntegralZilberPink`. Both unrestricted assertions are open in this library.

* The [section ring](ZilberPink/HolomorphicSections.lean) on an open set consists of scalar functions locally represented by the indicated germs. For a period closure, [local embedding coordinates](ZilberPink/PeriodFunctions.lean) identify these with restrictions of ambient holomorphic functions. The construction works for a singular subset.
* The presheaf is a Mathlib sheaf of commutative rings. [Equality in the stalk](ZilberPink/AnalyticGermRing.lean) means equality in some neighborhood. Nonvanishing at the point gives a local inverse. Every stalk is [local and reduced](ZilberPink/AnalyticLocalRing.lean).
* [`HasCoordinates`](ZilberPink/AnalyticOpenChart.lean) asks for a homeomorphism of open sets onto an open neighborhood of zero in $\mathbb C^k$. At **every** point of its source, a scalar function germ is a section germ if and only if it becomes holomorphic in those coordinates. [`periodSpace`](ZilberPink/PeriodImageSheaf.lean) carries the locally ringed space structure. The chart condition is equivalent to the earlier period regularity test, in the same dimension. The [ambient version](ZilberPink/AmbientRegularity.lean) treats the local slice of the generic real domain.
* [`SheafDefect`](ZilberPink/PeriodSheafDefect.lean) tests both dimensions using such coordinates. [`atypicalBySheaf_eq`](ZilberPink/PeriodSheafAtypical.lean) proves equality of the two families of special subvarieties, including those whose entire image consists of singular periods of the base.

These equivalences require no comparison hypothesis. They concern the fixed-level analytic model. A formal comparison with the analytification of the reduced algebraic image closure is still missing. See [the examples](EXAMPLES.md) for an application with a nonempty atypical locus.
