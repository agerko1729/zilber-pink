# Which period image does the theorem test?

[Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) include a special subvariety whenever its **entire** period image lies in the singular locus of the ambient period image. The [manuscript](../integral-zilber-pink.pdf) uses the reduced image closure in the chosen quotient. Neither a critical point of the map nor a singularity of the source by itself is the stated test.

## The two propositions

- [`TorsionFreeFiniteness`](ZilberPink/QuotientFiniteness.lean) asks for both finiteness conclusions using the **closure** test. Its group $\Gamma$ consists of integral isometries, is torsion-free and contains the monodromy in a reference lattice. It need not be arithmetic. The ambient space is the quotient of polarized filtrations. The numerical test uses the real orbit and holomorphic flag ranks. This proposition remains unproved in general.
- [`StrongFiniteness`](ZilberPink/Conjecture.lean) asks for both conclusions using **any** Zariski closed subset of the base as the second test. It does not name a quotient. It applies to the first question once the singular preimage is known to be proper and Zariski closed.

Both conclusions give finitely many maximal members, coverage by those members and a closed union, first for the numerical class, then for the combined class. [`ChosenConclusion`](ZilberPink/ChosenConclusion.lean) also requires proper unions.

## Quotient charts

[`flagSlice`](ZilberPink/FlagSlice.lean) removes changes of frame preserving the filtration. Relative to a frame $C$, nearby flags are represented uniquely by $C R$ with $R$ unipotent and strictly lowering off the diagonal. Integral isometries [identifying nearby polarized flags](ZilberPink/IntegralFlags.lean) must already identify the central pair. Stabilizers are finite.

For torsion-free $\Gamma$, the [slice charts](ZilberPink/PolarizedSlice.lean) embed openly into the Hausdorff quotient. The [changes of chart](ZilberPink/PolarizedTransitions.lean) extend holomorphically to ambient neighborhoods. [`RegularAt`](ZilberPink/RegularGerm.lean) asks for local holomorphic parameters and a holomorphic inverse recovering **every nearby point** of the subset. Thus a chart of just one branch does not suffice. Regularity in these quotient charts is independent of the chosen chart.

[`liftedSingular`](ZilberPink/LiftedSingular.lean) tests the inverse image of the **actual** period image in flag coordinates. [`closureSingular`](ZilberPink/PeriodClosure.lean) tests its **topological closure in the polarized quotient**. A [regular germ is locally closed](ZilberPink/SliceClosure.lean), so at an attained point regular in the actual image the closure is regular too. The proof does not identify the two tests in general.

## Cases proved without an image model

Under the group hypotheses of `TorsionFreeFiniteness`, the [numerical and combined classes are empty](ZilberPink/PeriodClosure.lean) in lattice rank at most three, or in any rank at period dimension zero. They are also empty [in domain dimension at most one](ZilberPink/DomainSlice.lean) if $\Gamma$ preserves the [generic group](ZilberPink/GenericMarking.lean) in the reference marking. Monodromy always preserves this group.

At zero period rank the map is [constant](ZilberPink/ChosenPeriodZero.lean). At positive period rank there is a [varying holomorphic germ](ZilberPink/VaryingSlice.lean) through each attained flag. In low rank the [polarization equations](ZilberPink/PolarizedGauge.lean) have derivative kernel of dimension at most one. There is also a [bound by the domain dimension](ZilberPink/DomainSlice.lean) using the generic group. The implicit function theorem and the open mapping theorem on a varying complex line then show that the **whole** lifted image germ is a smooth curve. The proof allows ramification of the map. It does not claim regularity at points of the closure outside the image.

A separate [finiteness proof](ZilberPink/SaturatedConclusion.lean) applies to any chosen rational subgroup and **any prescribed test with proper Zariski closed preimage**. Subvarieties inside that preimage have [strictly smaller period rank](ZilberPink/SaturatedPeriod.lean). If the ambient period rank is at most one, each component of the preimage has period rank zero. [Constancy of group dimension](ZilberPink/SingularFlat.lean) extends along arcs to singular points of the component. Any special subvariety it contains must therefore equal the component. In this case numerical finiteness suffices, and it holds in ranks at most three.

## In general rank

[`torsionFreeFiniteness_of_inputs`](ZilberPink/QuotientFiniteness.lean) requires algebraicity of the transported group loci, closedness and properness of the singular preimage, and [arithmetic comparison families](COMPARISON.md) on a specified finite list. These hypotheses are still open in general.

One way to obtain the singular preimage is to supply a [dense factorization](ZilberPink/ChosenModel.lean) through an irreducible quasi-projective model. [Lean proves that the analytic singular set of every such model is proper and Zariski closed](ZilberPink/SingularLocus.lean). Regularity is characterized by a projection to the intrinsic dimension that is injective on the germ. [Germ injectivity](ZilberPink/RegularProjection.lean) is Zariski open by removing the diagonal from the locus of pairs with equal projections, then taking classical closure. The inverse of the projection on the germ is holomorphic.

For a Zariski-continuous map, [`ComparesClosure`](ZilberPink/ClosureModel.lean) suffices to transfer this result. It requires a biholomorphism between the model germ and **the closure germ** at every attained period. A set injection or matching ranks alone cannot identify the singularities. On a [smooth projective base](ALGEBRAICITY.md), Zariski continuity follows from preservation of holomorphic plots, and the transported group loci are algebraic.

**The factorization with its germ comparison is unproved in general.** We have not constructed the reduced analytic image, the [Bakker–Brunebarbe–Tsimerman algebraization](https://benjamin-bakker.github.io/griffiths.pdf) or the identification with the chosen Mumford–Tate quotient and its geometric dimensions. Where a finite stabilizer acts nontrivially, open slice charts can fail even over a smooth image. In that case failure of this chart test is not evidence of a singularity in the coarse quotient. Changing the group can change the test.
