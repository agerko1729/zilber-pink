# The integral input to Zilber–Pink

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
