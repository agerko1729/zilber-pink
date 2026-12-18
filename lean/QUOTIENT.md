# Which period image does the theorem test?

[Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) include a special subvariety whenever its **entire** period image lies in the singular locus of the ambient period image. The [manuscript](../integral-zilber-pink.pdf) uses the reduced image closure in the chosen quotient. Neither a critical point of the map nor a singularity of the source by itself is the stated test.

## Two formulations

- [`PeriodFiniteness`](ZilberPink/PeriodFiniteness.lean) asks for both finiteness conclusions using the **closure** test. Its group $\Gamma$ consists of integral isometries and contains the monodromy in a reference lattice. It need not be arithmetic. The ambient space is the quotient of polarized filtrations. The numerical test uses the real orbit and holomorphic flag ranks. This proposition remains unproved in general.
- [`StrongFiniteness`](ZilberPink/Conjecture.lean) asks for both conclusions using **any** Zariski closed subset of the base as the second test. It does not name a quotient. It applies to the first question once the singular preimage is known to be proper and Zariski closed.

Both conclusions give finitely many maximal members, coverage by those members and a closed union, first for the numerical class, then for the combined class. [`ChosenConclusion`](ZilberPink/ChosenConclusion.lean) also requires proper unions.

## Quotient charts

[`flagSlice`](ZilberPink/FlagSlice.lean) removes changes of frame preserving the filtration. Relative to a frame $C$, nearby flags are represented uniquely by $C R$ with $R$ unipotent and strictly lowering off the diagonal. Integral isometries [identifying nearby polarized flags](ZilberPink/IntegralFlags.lean) must already identify the central pair. Stabilizers are finite.

For torsion-free $\Gamma$, the [slice charts](ZilberPink/PolarizedSlice.lean) embed openly into the Hausdorff quotient. The [changes of chart](ZilberPink/PolarizedTransitions.lean) extend holomorphically to ambient neighborhoods. [`RegularAt`](ZilberPink/RegularGerm.lean) asks for local holomorphic parameters and a holomorphic inverse recovering **every nearby point** of the subset. Thus a chart of just one branch does not suffice. Regularity in these quotient charts is independent of the chosen chart.

[`liftedSingular`](ZilberPink/LiftedSingular.lean) tests the inverse image of the **actual** period image in flag coordinates. [`closureSingular`](ZilberPink/PeriodClosure.lean) tests its **topological closure in the polarized quotient**. A [regular germ is locally closed](ZilberPink/SliceClosure.lean), so at an attained point regular in the actual image the closure is regular too. The proof does not identify the two tests in general.

## Finite stabilizers

The open slice test is insufficient when a stabilizer identifies arbitrarily close distinct flags. Even a smooth image can lack such an ambient chart. The general test [`periodSingular`](ZilberPink/PeriodSingular.lean) uses functions on the quotient of polarized flags. It agrees with `closureSingular` for torsion-free groups.

- [`FrameHolomorphic`](ZilberPink/QuotientRegularDefs.lean) means that the function pulled back to frames extends holomorphically near a representative, with equality required on the subset. This is independent of the representative. [Averaging over the finite stabilizer](ZilberPink/QuotientExtension.lean) also gives local extension on the quotient.
- `RegularQuotient` requires mutually inverse coordinates on the whole subset germ. The coordinates must be frame-holomorphic. Their inverse must be continuous at the center and pull every frame-holomorphic scalar germ back to a holomorphic germ. Lean proves agreement with the [open slice test wherever available](ZilberPink/QuotientRegularity.lean) and with [regularity of any model germ](ZilberPink/QuotientModelGerm.lean) carrying the same holomorphic functions.
- For a [regular lifted curve](ZilberPink/QuotientCurveAction.lean), the nearby fibers are exactly the orbits of a finite group of holomorphic germ maps. [Average to linearize that action](ZilberPink/CurveInvariants.lean). Raise the resulting coordinate to the power given by the order of the **image of the derivative character**. This separates the orbits even if the action has a kernel. [Analytic descent](ZilberPink/CurveParameter.lean) proves regularity downstairs, including at the branch point. [Isolated germs](ZilberPink/RamifiedClosure.lean) also descend. No such smoothness assertion is made for arbitrary higher-dimensional finite quotients.

## Cases proved without an image model

Under the group hypotheses of `PeriodFiniteness`, the [numerical and combined classes are empty](ZilberPink/PeriodSingular.lean) in lattice rank at most three, or in any rank at period dimension zero. They are also empty in domain dimension at most one if $\Gamma$ preserves the [generic group](ZilberPink/GenericMarking.lean) in the reference marking. Monodromy always preserves this group.

At zero period rank the map is [constant](ZilberPink/ChosenPeriodZero.lean). At positive period rank there is a [varying holomorphic germ](ZilberPink/VaryingSlice.lean) through each attained flag. In low rank the [polarization equations](ZilberPink/PolarizedGauge.lean) have derivative kernel of dimension at most one. There is also a [bound by the domain dimension](ZilberPink/DomainSlice.lean) using the generic group. The implicit function theorem and the open mapping theorem on a varying complex line then show that the **whole** lifted image germ is a smooth curve. The proof allows ramification of the map. It does not claim regularity at points of the closure outside the image.

A separate [finiteness proof](ZilberPink/SaturatedConclusion.lean) applies to any chosen rational subgroup and **any prescribed test with proper Zariski closed preimage**. Subvarieties inside that preimage have [strictly smaller period rank](ZilberPink/SaturatedPeriod.lean). If the ambient period rank is at most one, each component of the preimage has period rank zero. [Constancy of group dimension](ZilberPink/SingularFlat.lean) extends along arcs to singular points of the component. Any special subvariety it contains must therefore equal the component. In this case numerical finiteness suffices, and it holds in ranks at most three.

## Compact bases

The [polarized period map](ZilberPink/CompactPeriodImage.lean) is continuous for the classical topology. On a compact smooth base its image is closed. The singular preimage is **proper in arbitrary period dimension**. The proof finds [an attained regular period](ZilberPink/CompactRegularPeriod.lean) over each open set of frames meeting the image. It uses a flag with minimal stabilizer, analytic sections on compact pieces, Baire’s theorem and the [smoothness of a holomorphic retract](ZilberPink/HolomorphicRetraction.lean).

When **period dimension is at most one**, each lifted image germ is a [finite union of analytic arc germs](ZilberPink/CompactPeriodCurve.lean). [Rank at most one](ZilberPink/RankOneCurve.lean) gives a single arc germ from each plotted lift. [Compactness](ZilberPink/CompactArcs.lean) and the finite stabilizers give the assertion for the whole image. A finite union of such arcs is [regular away from the center](ZilberPink/ArcRegularity.lean) on a sufficiently small neighborhood. Hence [only finitely many quotient values are singular](ZilberPink/CompactPeriodSingular.lean). Their [preimages are algebraic](ZilberPink/FinitePeriodPreimage.lean) by local filtration equations and Chow.

For period dimension one, write $\Phi_\Gamma$ for the chosen period map and $a(x)$ for the orbit dimension of the point group. Then [Lean proves](ZilberPink/ExceptionalPeriods.lean)

$$
\text{both finiteness conclusions}\quad\Longleftrightarrow\quad
\Phi_\Gamma\big(\{x: a(x)+2\le a(S)\}\big)\ \text{is finite}.
$$

The right side counts **distinct periods**. Each fiber can have positive dimension. Every proper special subvariety has period dimension zero and [constant period](ZilberPink/ConstantPeriodImage.lean). [Numerical members](ZilberPink/NumericalPeriodOne.lean) are all maximal and cover exactly the indicated points. The fibers are Zariski closed, with finitely many irreducible components. The right side remains unproved in general. One [sufficient arithmetic hypothesis](ZilberPink/PeriodFiniteness.lean) is a comparison family for the whole base.

## Remaining hypotheses

In **all** ranks and period dimensions on a smooth compact base, either of two [exact size criteria](TENSORS.md) suffices without any closedness premise on the singular preimage. Both criteria concern the maximal members of the two classes. Neither bound has been proved in general.

For higher lattice rank and positive period dimension, [`periodFiniteness_of_inputs`](ZilberPink/PeriodFiniteness.lean) asks for [arithmetic comparison families](COMPARISON.md) on a finite list and the remaining geometric inputs below.

| Base | Period dimension | Additional geometric inputs |
| --- | --- | --- |
| Compact | At most one | None |
| Compact | At least two | Zariski closedness of the singular preimage |
| Noncompact | Positive | Properness and Zariski closedness of the singular preimage, and algebraicity of the transported group loci |

A sufficient [period model](ZilberPink/PeriodModel.lean) consists of a Zariski-continuous dominant map into an irreducible quasi-projective model and a comparison of pointed closure germs at every attained period. The comparison identifies the relative holomorphic functions. The model’s [analytic singular set is proper and Zariski closed](ZilberPink/SingularLocus.lean). Regularity is characterized by a projection to the intrinsic dimension that is injective on the germ. [Germ injectivity](ZilberPink/RegularProjection.lean) is Zariski open by removing the diagonal from the locus of pairs with equal projections, then taking classical closure. The inverse of the projection on the germ is holomorphic.

**Existence of the period model with its germ comparison is unproved in general.** A set injection or matching ranks alone cannot identify singularities. We have not constructed the [Bakker–Brunebarbe–Tsimerman algebraization](https://benjamin-bakker.github.io/griffiths.pdf) or proved that our quotient and closure have the same reduced germs and geometric dimensions as in the chosen Mumford–Tate domain quotient. The group hypotheses here refer to a single integral lattice. Comparisons under a change of arithmetic level or finite extension also remain separate. The [boundary argument](ALGEBRAICITY.md) addresses the transported loci under an extension hypothesis.
