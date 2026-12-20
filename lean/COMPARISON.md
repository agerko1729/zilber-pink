# What the two graph comparisons prove

**[Two singleton criteria](POINTS.md).** On complex affine opens the library’s analytic conjecture is equivalent to finiteness of maximal atypical singletons for embedded weight-one systems. On rational affine opens finiteness of optimal singletons suffices for all complex closed inputs on arithmetic bases. A separate [pointwise matching hypothesis](ZilberPink/PointRealizationTest.lean) would extend the rational result to general complex bases. The singleton estimates and the matching hypothesis remain open.

The [period guide](PERIOD.md) gives the smaller weight-zero tests with full monodromy Lie algebra and the compact theorem in terms of height, sections and mean jet order. The [general reduction](ZilberPink/ABARealization.lean) separates representability on a cover from arithmetic finiteness on stable bases.

**The general integral Zilber–Pink claim is open in this Lean project.** The key arithmetic deduction is [`OptimalGraphEstimates.finite_defined`](ZilberPink/OptimalGraphEstimates.lean). On a smooth ambient model stable over the algebraic numbers, given the specified graph and size estimates, it proves that a closed arithmetic input has only finitely many optimal subvarieties and that each is defined over the algebraic numbers. The hypotheses concern a particular variation on a fixed base. Defining the base over the algebraic numbers alone does not justify arithmetic descent for arbitrary variations.

## How the deduction works

Write $a(Z)$ for the flag orbit dimension and $e(Z)=a(Z)-\dim Z$ for the defect used in §8. A subvariety $Z$ is optimal in an input if every strict enlargement inside that input has larger defect.

1. At a marked graph germ over $Y$, the derivative of the moving flag modulo its stabilizer is the derivative of the original flag along the projection minus the derivative of the marking. [`ComparisonGerm.rank`](ZilberPink/ComparisonGerm.lean) proves $a(Y)+\dim Z\le\dim Y+a(Z)$ by rank-nullity. If $Z\subseteq Y$ in the same input and $Z$ is optimal, equality of the subvarieties follows.
2. First take $Y$ to be the [arithmetic envelope](ZilberPink/ArithmeticClosure.lean) of $Z$. Lean constructs this envelope in a projective model stable under automorphisms of $\mathbb C$ fixing $\overline{\mathbb Q}$. Each component of an invariant closed locus has finite orbit and [descends](ZilberPink/EquationsDescent.lean). This proves irreducibility of the envelope. The first comparison gives descent of an optimum. It requests a graph only for a nonarithmetic optimum. Then $a(Y)\ge a(Z)+2$ automatically. Indeed, for any strict enlargement $Y$ of an optimum the source dimension increases by at least one and the defect increases strictly. The orbit dimension must therefore increase by at least two.
3. If infinitely many optima remain, [Northcott finiteness](ZilberPink/HeightCost.lean) gives a sequence with $B(Z_i)\ge i+2$. The second comparison gives $Z_i=Y_i$ eventually. The [two size hypotheses](ZilberPink/OptimalGraphEstimates.lean) would then make both $B(Z_i)$ and $H(Z_i)$ subpower in their maximum, an impossibility.

[`ComparisonFamily`](ZilberPink/ComparisonFamilies.lean) applies this argument on a **high power of an auxiliary family**. Its coordinates identify the eligible loci and both dimensions. [`ArithmeticPower.uniform`](ZilberPink/ComparisonFamilies.lean) gives a uniform bound on the number of optima in the fibers under the family laws and component bounds. For use with the earlier `AmbientReduction` interface, [`PowerCoordinates.estimates_of_optimal_graphs`](ZilberPink/OptimalArithmeticPower.lean) repackages the proved finiteness and descent. At this later stage the sequence test on optima is vacuous, so a zero auxiliary cost suffices. The earlier size argument uses the two supplied costs.

The conclusion about fields of definition is for the auxiliary input. The matching data in [PowerCoordinates](ZilberPink/ArithmeticPower.lean) use a bijection on the indicated point sets and conditions on irreducible loci and their dimensions. The [filtered projection data](ZilberPink/Realization.lean) can use separate linear witnesses for different nested pairs. These interfaces impose no common morphism of variations. Every fiber of the cover lies in a finite group orbit. The group action need not preserve the fiber. No realization of these data for general variations has been supplied.

## Orbit increments and fibers

Here is the pure, common-weight case of the inequality used in §8.3, attributed in the manuscript to [EZP, Lemma 6.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1541-L1588). Let $f$ be a regular map between smooth irreducible models and let $Z\subseteq Y$ be subvarieties of the source. Let $L$ be a finite list of variations on the source. Suppose the pullback of a list $K$ from the target is a sublist of $L$. Write $f_* Z$ for the relative Zariski closure of $f(Z)$. Using the joint point group of each direct sum, [Lean proves](ZilberPink/MTListRanks.lean)

$$
0\le a_L(Z)-a_K(f_* Z)\le a_L(Y)-a_K(f_* Y).
$$

More generally, a [local rational Hodge quotient](ZilberPink/MTVariationQuotient.lean) suffices. In local flat coordinates a fixed rational surjection must intertwine the Hodge torus operators throughout a neighborhood. The variation on the target is [pulled back](ZilberPink/MTPullback.lean) before applying this test. No assumption that the map is proper or onto is needed.

- At one point the [Mumford–Tate group and Lie algebra](ZilberPink/MTSurjective.lean) map onto those of the quotient. The group assertion concerns complex points. The inverse image of a rational group is rational in the subgroup preserving the kernel. In the other direction, the image closure contains the Hodge torus. A [local section](ZilberPink/MTLocalSection.lean) at the identity lifts arcs, and connectedness propagates surjectivity. [Strictness](ZilberPink/MTFiltration.lean) follows by projecting to sums of adjoint Hodge eigenspaces. The right inverse used for writing the matrix formulas need not preserve the splitting.
- Within a local marking, [simultaneous maximal dimensions](ZilberPink/MTGenericProjection.lean) occur arbitrarily close to the chosen center with a fixed generic Lie algebra. [Lower semicontinuity](ZilberPink/MTKernelLimit.lean) applied to the kernel and the projected Lie algebra, together with strictness, realizes all four ranks in one pair of filtrations. This argument allows singular $Z$ and $Y$.
- A [generic local section](ZilberPink/MTGenericSection.lean) over a nonempty relatively open piece in the classical topology proves [equality of the group, orbit and period dimensions](ZilberPink/MTPullbackRanks.lean) with those on the image closure. [Direct sums](ZilberPink/MTDirectSum.lean) supply actual integral variations and [sublist projections](ZilberPink/MTListSum.lean). The orbit dimension need not be additive across slots.

For any [regular map in projective charts](ZilberPink/DominatingModel.lean) and fixed source subvariety $Y$, every irreducible component $C$ of every fiber of $f|_Y$ satisfies

$$
\dim C\ge \dim Y-\dim f_*Y.
$$

The [dimension proof](ZilberPink/UFFiberDimension.lean) isolates a point of $C$ using its regular parameters together with the target coordinates. It uses a differential rank estimate on $Y$. The [number of components](ZilberPink/UFRegularFibers.lean) is bounded uniformly in the target point. Neither result requires smoothness of the ambient models. For the counting argument, [induction on affine families](ZilberPink/UFInduction.lean) drops one variable at a time. Above a projected prime, [passage to its residue field](ZilberPink/UFCounting.lean) bounds the number of incomparable primes by a univariate degree off an exceptional set. Noetherian induction handles the exceptional part. The resulting [affine bound](ZilberPink/UFEquations.lean) works for any number of equations in a fixed number of variables with bounded total degree. A finite cover by [projective charts](ZilberPink/UFChartBounds.lean) transfers it to regular maps. There is **no explicit estimate**. For background see the Stacks Project on [dimensions of fibers](https://stacks.math.columbia.edu/tag/0B2H) and [components of fibers](https://stacks.math.columbia.edu/tag/0553).

These results supply individual geometric laws used by [the fiber power argument](ZilberPink/FiberPower.lean). They give no arithmetic graph estimates or comparison family for an arbitrary variation. For the same inequality for lists of **arbitrary pure weights**, take endomorphisms slot by slot. [MXProjection](ZilberPink/MXProjection.lean) proves the result for the joint group at the original weights. See [MOVING.md](MOVING.md) for the comparison and its scope.

## Powers and complex inputs

The proposition [`ArithmeticPowerFinite`](ZilberPink/CFComplexInputs.lean) makes the remaining arithmetic step explicit. Fix a variation $W$ on a smooth irreducible model $B$ stable under field automorphisms fixing $\overline{\mathbb Q}$. Consider a closed family $A\subseteq D\times B$ for a smooth irreducible parameter model $D$ of dimension $t$. For parameter $d$, write $A_d$ for its fiber. In $D\times B^i$ set

$$
R_i=\{(d,x_1,\ldots,x_i)\mid x_j\in A_d\text{ for every }j\}.
$$

The [Segre products](ZilberPink/SPModel.lean) carry the Zariski topology of the product variety. The [joint variation](ZilberPink/SPJointPowers.lean) is the direct sum of the pullbacks of $W$ from the $i$ slots. The parameter has no independent Hodge data. The empty sum, used for $i=0$, has orbit dimension zero.

1. [`uniform_optima_of_power`](ZilberPink/SPFamilyLaws.lean) requires **finiteness of the optima in $R_{t+1}$**. It gives a single upper bound for the number of optima in $A_d$ for all $d$. This theorem needs no stability, field-of-definition or descent premise. Lean constructs all the abstract family laws, using [deletion of slots](ZilberPink/SPDelete.lean), [product dimensions](ZilberPink/SPDimension.lean), the orbit inequality and the [fiber estimates](ZilberPink/SPPowerFibers.lean). The combinatorial argument is adapted from [EZP, Lemma 3.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1029-L1136). See also [Barroero and Dill, §10](https://arxiv.org/pdf/2103.07422v4) for change of ground field in distinguished categories.
2. The [coefficient family](ZilberPink/CFFamily.lean) realizes any Zariski closed subset of $B$ as $A_d$ for some possibly transcendental parameter. The parameter model is a product of affine lines. For stable $B$ the incidence condition is invariant under simultaneous field automorphisms of the two factors. The [powers](ZilberPink/SPPowerArithmetic.lean) are then defined by equations over $\overline{\mathbb Q}$. Individual fibers need not be.
3. `ArithmeticPowerFinite` asks for finiteness in the first step only for stable $D$ with $R_{t+1}$ defined over $\overline{\mathbb Q}$. Thus it implies finiteness on **every complex closed input** of $B$. For a class of pure variations on stable models closed under these external powers, [finiteness on arithmetic inputs is equivalent to finiteness on complex inputs](ZilberPink/CFArithmeticInputs.lean). There is no need to assume or conclude descent of the individual optima in this equivalence.


[CFPower](ZilberPink/CFPower.lean) also constructs the earlier comparison family from graph estimates on the actual joint power. The estimates are stronger than the finiteness assumption in step 1. There are no graph assumptions on individual fibers.

## Realization on a cover

The separate [realization](ZilberPink/CFRealization.lean) for a given $V$ consists of the following.

- A closed, surjective regular map $f$ from a smooth irreducible model $C$. A finite group acts continuously and any two points of a fiber are related by the action.
- A regular locally closed embedding $i$ of $C$ into a smooth stable model $B$, and variations $W$ on $B$ and $U$ on $C$ of a common weight. Locally in flat coordinates $U$ is a rational Hodge quotient of $i^*W$.
- A constant $c$ with $a_{f^*V}(Z)=a_U(Z)+c$ for **every** irreducible subvariety $Z$ of $C$. The weight of $V$ may differ from that of $U$.

The [polarization adjoint](ZilberPink/HCSubobject.lean) turns a local Hodge injection into a quotient in the opposite direction. Thus an actual same-weight local subquotient suffices. From a regular map $g$ into a stable model, [the graph construction](ZilberPink/CFGraph.lean) produces the embedding using a product with the projective space of the original coordinates on $C$. The power hypothesis must then hold for the variation pulled back to **that product**. Stability of $C$ or the graph is unnecessary.

Given this realization and `ArithmeticPowerFinite` for $W$, Lean proves finiteness of the optima on **all** closed inputs of $V$. [CFConclusion](ZilberPink/CFConclusion.lean) deduces both atypical-locus conclusions subject also to [the transport and period hypotheses](QUOTIENT.md) on noncompact bases. Lean proves those hypotheses on compact bases. The universal implication is `arithmeticFiniteness_of_powerInputs`.

**The realization and the required arithmetic finiteness remain open.** [Hodge and period geometry](ZilberPink/AnalyticZilberPinkReduction.lean) holds on all smooth bases in the coordinate model. This formulation gives sufficient hypotheses. An inclusion of Lie algebras by itself does not construct a morphism of variations. The family in step 2 varies the closed input of a *given* variation. Section 6 instead varies the base and Hodge data to construct an arithmetic realization. The coefficient argument does not carry out that construction.

On **every smooth base** [the fixed-part theorem](ZilberPink/NFFixedPart.lean) holds and the [moving summand](MOVING.md#algebraic-monodromy) realizes the monodromy Lie algebra. [Both classes are empty](ZilberPink/SMDomain.lean) if the moving orbit dimension is at most one and the chosen level preserves that Lie algebra. In particular monodromy Lie dimension at most three suffices at the arithmetic level generated by monodromy and the integral domain group. Without the preservation assumption the numerical class is still empty. On compact bases, or with a [compact extension](ZilberPink/GOCompactExtension.lean), both finiteness conclusions hold for small monodromy at **every** allowed level. The full period dimension result also extends to such opens.

The [general implication](ZilberPink/MRConclusion.lean) separates three inputs. The first two remain open. They are arithmetic realization on a total space, finiteness on its arithmetic powers, and noncompact Hodge and period geometry. [An inclusion on the loop representations](ZilberPink/MRInclusion.lean) is sufficient for the transfer between existing variations. The [tensor subquotient version](ZilberPink/TSArithmetic.lean) also allows lists with several pure weights.

## Ordinary comparison

The manuscript adapts [Long and Le Blanc, Lemma 2.1 and Proposition 3.1](https://hexagonmath.org/pdf/2612.01663v1#page=5) and uses [Cattani–Deligne–Kaplan, Theorem 1.1](https://arxiv.org/pdf/alg-geom/9402009#page=2). There are now two Lean proofs of the Lie bound needed in §8.2.

Let $E$ be the image of the marking differential. Its [rational core](ZilberPink/RationalLieCore.lean) is the largest subspace of $E$ invariant under all field automorphisms of $\mathbb C$. It has a basis of integral matrices. If the rational relations of the Maurer–Cartan coefficient matrix persist locally, the equations for each integral value in $E$ admit a [local analytic solution](ZilberPink/GenericSystem.lean). Bracketing the lifting fields proves [closure under commutators](ZilberPink/MarkingSystem.lean) for the rational core. The full complex space $E$ need not be closed under brackets.

Assume that approaching algebraic points have marked Lie algebras in $E$. Their groups normalize the core, which contains the limiting grading. [Marked descent on a smooth base](ZilberPink/SmoothMarkedDescent.lean) through this rational normalizer gives a generic group at the limiting flag. Commuting with the grading recovers its directions [modulo the flag stabilizer](ZilberPink/NormalizerDescent.lean). This is the proof used by `MarkedGraph.ordinary`.

[The second proof](ZilberPink/MarkedLieDescent.lean) gives **full Lie inclusion** under the same approximation and marked descent hypotheses. [Generate a rational group](ZilberPink/GeneratedLie.lean) from all point groups with Lie algebra in $E$. They have prime vanishing ideals and normalize the core. A finite product is Zariski dense in the generated group. At a suitable element of this product every holomorphic arc in the group [lifts to arcs in the factors](ZilberPink/GeneratedArc.lean). This uses a [generic section](ZilberPink/GenericProjection.lean) for a coordinate projection and persistence of invertibility. Translate the differential to the identity and [differentiate the product](ZilberPink/ProductTangents.lean). The resulting sum of conjugates belongs to the core. Marked descent inside the generated group now gives a point attaining both generic ranks in the original patch. Its group contains the central point group and its **whole** Lie algebra is in $E$. This proves `OrdinaryInput.full_inclusion`. It does not produce the required approaching representatives.

For the upper bound, a tensor detecting the point group and minors of the Lie action give [integer polynomial conditions](ZilberPink/ArithmeticFlagBound.lean). At the polarized center, reality promotes the filtration condition to the pure tensor condition. [Local triangular elimination](ZilberPink/DetectorOrbitBound.lean) then bounds the derivative rank. This also works on countable unions of [orbit closures](ZilberPink/ClosureFlagBound.lean).

### Where the local data come from

[`FrameChart.ordinaryInput_of_deRham`](ZilberPink/RegularMarking.lean) constructs an [`OrdinaryInput`](ZilberPink/OrdinaryComparison.lean) from a horizontal comparison, a suitable immersed source, a regular base projection, one of the two descent conditions below and nearby representatives. [`optimum_defined_of_patches`](ZilberPink/PatchComparison.lean) constructs the source and the regular projection from local arithmetic data. It concludes that an optimum on an arithmetic input is itself defined over $\overline{\mathbb Q}$. The base must be smooth and stable over the algebraic numbers. The theorem assumes one of those descent conditions and [arithmetic patches](ZilberPink/ArithmeticPatch.lean) with the representative property on a nonempty relatively Zariski-open subset of $Z$.

- **Algebraic points and local charts.** Every finite complex tuple is a [limit of algebraic tuples](ZilberPink/TupleSpecialization.lean) preserving all its polynomial relations over $\overline{\mathbb Q}$. In a stable model this gives [classical density](ZilberPink/ProjectiveDensity.lean) on every arithmetic input, including at singular points. Separately, the tuple has a local holomorphic chart of its **own** relation locus with [regular Jacobian](ZilberPink/TupleDerivative.lean). The proof adds one coordinate at a time, either free or a [simple root](ZilberPink/RelationExtension.lean). It gives [a local parametrization of the arithmetic closure of a point](ZilberPink/ArithmeticLocalPlot.lean) at that very point.
- **The source over $\mathbb C$.** For every irreducible $Z$, [generic immersion](ZilberPink/GenericImmersion.lean) gives a local parametrization with analytic inverse and injective derivative on a nonempty Zariski open. After [homogenization](ZilberPink/ChartPrime.lean), chains ending at $Z$ give lower bounds on the coheight of a suitable affine prime. [Elimination](ZilberPink/PrimeChartOpen.lean) adds either a parameter or at least one unit of prime height. Slicing at projected levels gives the reverse bound. This proves that the parameter count equals $\dim Z$.
- **The graph and its center.** Given a comparison matrix $c$ on a base patch, [pair](ZilberPink/FrameTuple.lean) the normalized base coordinates with the entries of $c$. The [graph of this pair](ZilberPink/PatchSource.lean) above the parametrization has identity marking. The [Baire argument](ZilberPink/GenericGraphPoint.lean) gives simultaneous genericity in the base and frame coordinates arbitrarily close to the origin. After [recentering](ZilberPink/ImmersedSource.lean), the graph [factors](ZilberPink/FrameComparison.lean) through a chart of the frame tuple’s relation locus. [Specialization](ZilberPink/PatchRegularity.lean) shows that the base projection on this locus is regular. This does not require the analytic inverse of the base chart to be regular.
- **Regularity.** With $c\Psi=\sigma$, $cS=F_{\rm dR}$ and $dc=-\Gamma c$, the [product rule](ZilberPink/HorizontalConnection.lean) gives $\Psi^{-1}d\Psi=\sigma^{-1}(d\sigma+\Gamma\sigma)$. The flag in the moving frame is represented by $\Psi^{-1}S=\sigma^{-1}F_{\rm dR}$. If the de Rham data are regular over the algebraic numbers along the tuple chart, rational relations in the two resulting matrices persist. [BaseDeRham](ZilberPink/BaseDeRham.lean) pulls the regular flag frame and connection in affine base coordinates back to the arithmetic chart by the chain rule. The comparison $c$ need only be holomorphic.
- **Approximation.** A [constant-rank argument](ZilberPink/ConstantRank.lean) makes the marking differential have [the same image](ZilberPink/MarkingRank.lean) at nearby points in the identity fiber. Given representatives with a local group bound on arithmetic loci, [classical density and the differential calculation](ZilberPink/OrdinaryLimit.lean) supply the algebraic points used by the normalizer argument.

There are two ways to supply the descent premise in the patch theorem.

- [Closed tensor orbits](ZilberPink/TensorMarkedDescent.lean) suffice in all dimensions. This means Zariski closedness of the loci selected by integral isometry orbits of balanced tensors. Intersect the target rational group $G$ with a largest nearby point group $H$ on the arithmetic locus in the original marking. The intersection contains the point groups of the approaching algebraic points. A detector gives Zariski closedness of its transported containment locus. The Zariski closure of the algebraic points of that locus is defined over the algebraic numbers and contains the center. Thus the transported locus contains the whole arithmetic envelope. At a point realizing $H$ this forces $\dim\operatorname{Lie}H \le \dim\operatorname{Lie}(H\cap G)$. Lie containment in the reverse direction gives equality. Since $H$ is a point group, its Lie algebra determines containment in a rational group. Hence $H\subseteq G$ in the **original marking**. The [bounded component property for the tensor variations](ZilberPink/AlgebraicTransport.lean) implies the closed tensor-orbit hypothesis.
- If the [arithmetic envelope has dimension at most one](ZilberPink/CurveSheet.lean), no tensor algebraicity is needed. Lean constructs a local immersion at the arithmetic-generic center with parameter dimension at most one. Each fixed integral class then satisfies the local alternative by [one-variable analyticity](ZilberPink/SheetDescent.lean). This works in an ambient space of arbitrary dimension. The theorem `optimum_defined_of_patches_curve` uses it on any arithmetic input whose components have dimension at most one.

The earlier [argument with spaces of bounded classes](ZilberPink/ArithmeticPlot.lean) asks for projections classically open off a proper closed subset of the arithmetic locus. The revised patch theorem has **no such premise**. It still requires the comparison representatives.

### Why the comparison matrix matters

[`HasRepresentatives`](ZilberPink/PatchComparison.lean) concerns nearby points in $Z$ generic over $\overline{\mathbb Q}$ in its envelope. For each eligible regular chart of the joint tuple, every neighborhood of the origin must contain a representative. The origin itself is allowed. A [representative](ZilberPink/OrdinaryLimit.lean) belongs to the identity fiber. Locally on some arithmetic subvariety through its projection, all point groups in the given marking must lie in a rational group whose Lie algebra is in the image of the marking differential at the representative.

This cannot follow from regularity and horizontality for an arbitrary patch. [WeightTwoLine](ZilberPink/WeightTwoLine.lean) constructs a polarized integral line of type $(1,1)$ on the affine line. Give it identity comparison, constant filtration frame and zero connection. The moving matrix on the tuple relation locus is still the identity, since its entries at the center are algebraic. The [differential](ZilberPink/RepresentativeObstruction.lean) is zero, while the nonzero weight forces the identity matrix to belong to the Lie algebra. This rules out representatives for this particular choice. The desired Zilber–Pink conclusion holds for the line.

On the [same variation and base plot](ZilberPink/WeightTwoComparison.lean), a transcendental constant comparison and its inverse as filtration frame give the same de Rham frame and zero connection. This time the origin is a representative. The [derivative criterion](ZilberPink/TranscendentalDerivative.lean) applies to a germ regular over the algebraic numbers on a regular chart of the tuple’s own relation locus. If all its first partial derivatives vanish at the center, its value there is algebraic. Applied to the variable matrix entry this gives surjectivity of the marking differential in rank one.

More generally, for a locally constant rank-one comparison of nonzero weight on a stable model, given a full-dimensional source plot at the center, [`HasRepresentatives` holds exactly when the scalar is transcendental](ZilberPink/RepresentativeCriterion.lean). The affine-line existence argument chooses a scalar by cardinality. It does not identify that scalar with any prescribed geometric period.

### A variation for which every ordinary graph fails

[AlgebraicSlope](ZilberPink/AlgebraicSlope.lean) constructs a constant polarized variation of weight one and rank two with first line of slope $\tau=\sqrt{2}+i$. The [rational equations of the moving frame](ZilberPink/AlgebraicLine.lean) include the homogeneous equation obtained from a polynomial for $\tau$. Continuity fixes the root locally. As the original line is constant, every marking derivative must preserve it. Yet the rational point group has a Lie direction moving the line. If every integral Lie matrix preserved it, taking imaginary parts would force the upper right matrix entry to be zero. This is impossible for a spanning set since the grading has a nonzero upper right entry.

Consequently [no ordinary input exists for this variation](ZilberPink/AlgebraicSlopeObstruction.lean), for any choice of the marking germ. A patch with zero connection exists, while on a stable model the representative condition fails for every patch at an immersed source point. [AffineObstruction](ZilberPink/AffineObstruction.lean) exhibits a nonarithmetic point on the arithmetic affine line whose envelope is the whole line. The point is not optimal. The restricted graph estimates hold and Lean proves both locus conclusions. This rules out demanding ordinary inputs on **all** nonarithmetic subvarieties of arbitrary variations. The example does not supply the path-geometric presentation required by the manuscript or rule out comparisons for a different auxiliary system.

## Finite precision

The sampling and tangent argument follows [OpenAI, *Effective Zilber–Pink for mixed Shimura varieties* (EZP), Lemmas 8.2–8.3 and the argument following them](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L3008-L3209). The dyadic sampling estimate and the use of a detecting tensor are changes to that argument.

- With scale $u$ tending to infinity and $g\ge0$ fixed, [moderate growth](ZilberPink/Residue.lean) requires an eventual bound $\exp(u^r)$ for **each** real $r>g$. Negligibility requires an eventual bound $\exp(-u^r)$ for **some** $r>g$. Lean checks the ultrafilter inverse criterion.
- [HeightTests](ZilberPink/HeightTests.lean) bounds the length of the finite test list and proves eventual inclusion of every low polynomial sequence. Heights are individual affine logarithmic heights in base two per field degree. [`LowHeightList`](ZilberPink/ListVanishing.lean) controls every single selection. It imposes neither a common field nor a subpower length. [`LowMatrix`](ZilberPink/HeightMinor.lean) requires a single field for the matrix at each index.
- [Grid interpolation](ZilberPink/GridSampling.lean) gives small rational offsets avoiding any finite list of nonzero polynomials. For a separate step, [dyadic summation](ZilberPink/DyadicSampling.lean) gives a point of the unit cube where $|d|^3\le8C|f|$ whenever $C|f|\le1$, simultaneously for all tested value–derivative pairs. For $N$ pairs and a common directional Lipschitz bound $M$ on the derivatives one may take $C=16(N+1)(2M+1)$. Thus [polynomial sampling](ZilberPink/PolynomialSampling.lean) needs no countable saturation. It starts with quantitative bounds on a parametrized graph.
- [`Samples.correct`](ZilberPink/SampleCorrection.lean) gives exact kernel vectors with negligible corrections and eventually independent projections. It uses gap at the displaced point, a [maximal rank minor](ZilberPink/GapDirections.lean) and a moderate left inverse for the original projections. In [`PrecisionInput`](ZilberPink/PrecisionComparison.lean), the intended roles of `x` and `z` are the two affine frame points $p$ and $q$ of the manuscript. `L` is the ultrafilter. The record does not require `x` to lie on the graph above $Z$ or `v` to consist of derivatives there. It does not specify the geometric coordinates of `chart`. The field `exactLocus` says that certain equations vanishing at the center vanish on the chart germ. It only gives inclusion in their zeros. The fields `detects`, `lifts` and `kernel` supply the links to the moving flag and the required tangent directions.

[Bounded tensor detection](TENSORS.md) constructs the low equations for the filtered-line and rank tests. This uses the marked **generic** Hodge basis cost, which can be as large as $u$. The logarithmic heights of the coefficients are subpower. The sample and graph must have compatible affine coordinates and markings.

## Strength of the arithmetic hypothesis

On a smooth stable model with arithmetic input, [`optimalGraphEstimates_iff`](ZilberPink/OptimalGraphEstimates.lean) proves that `OptimalGraphEstimates` is **equivalent to finiteness and arithmetic descent of the optima**. The converse holds for *any* two cost functions. After descent there are no nonarithmetic optima. After finiteness there is no sequence of optima with unbounded cost. The height control can be constant. The equivalence gives no independent construction of comparison graphs. The field `ArithmeticPower.basisCost` has no required relation to the marked tensor costs defined in [PointBasisHeight](ZilberPink/PointBasisHeight.lean).

### The stronger component test

The earlier [`GraphEstimates`](ZilberPink/ArithmeticComparison.lean) suffices by `GraphEstimates.optimal`. Its ordinary comparison applies when the orbit dimension drops by at least two from the arithmetic envelope. Its precision comparison requires this drop from each irreducible input component strictly containing the member. Every optimum passes that test. In higher dimensions it can include other subvarieties. The family now uses the optimum-only interface. The following consequences concern the stronger one.

The [cost audit](ZilberPink/GraphCostAudit.lean) proves a useful warning. Write $b_i=B(Z_i)\ge i+2$, $h_i=H(Z_i)$ and $u_i=\max(b_i,h_i)$. Subpower means that for each natural $k$ the $k$th power is eventually at most $u_i$. The implication “if $b$ is subpower then $h$ is subpower” is equivalent here to **$b$ is not subpower**. Otherwise $u_i^2\le u_i$ eventually, which is impossible. This implication supplies no independent small-basis theorem.

Since $B(Y_i)$ must be subpower, equality $Z_i=Y_i$ is ruled out along the chosen ultrafilter. Thus `GraphEstimates.strict_enlargement` gives $Z_i\subsetneq Y_i$ and $e(Y_i)\le e(Z_i)$ eventually on that ultrafilter, for every growing arithmetic sequence passing the component test. Deriving the graph and cost hypotheses is a substantial part of the open problem.

The same audit proves `basisCost_polynomial`. There must be a single $N$ such that $H(Z)\le B(Z)^N$ for arithmetic $Z$ in the input passing the component test with $B(Z)\ge N+2$. Otherwise one could select a sequence violating the bound at every exponent, making $B$ subpower in the maximum. This is a consequence for **abstract costs** supplied to the theorem. No estimate for a geometric Hodge basis follows without relating those costs to actual bases.

On an algebraic singleton, [`graphEstimates_singleton`](ZilberPink/GraphFiniteness.lean) applies in every rank with both costs equal to two. The ordinary premise has no nonarithmetic subvariety to test. There is no growing sequence for the precision premise. This verifies consistency on that input and does not exhibit the difficult comparisons.

[GraphSpread](ZilberPink/GraphSpread.lean) proves the estimates for every arithmetic input on a stable model if pointwise orbit dimensions differ by at most one on each input component. This includes lattice ranks at most three. Use the incidence height cost for $B$ and any $H$. Only components pass the test, and they have bounded cost.

For an arithmetic input of dimension at most one in any smooth stable ambient model, [GraphCurve](ZilberPink/GraphCurve.lean) gives an exact equivalence. **Existence of costs satisfying the revised graph estimates is equivalent to finiteness and arithmetic descent of the optima.** In this dimension the test against the components identifies precisely the optima. For the converse the arithmetic envelope lies inside every component containing the original subvariety. An orbit-dimension drop of at least two from the envelope therefore passes the component test. The ordinary premise has no remaining cases and the sequence premise has no growing sequences. This converse gives no independent proof of finiteness or descent.

[IdentityFamily](ZilberPink/IdentityFamily.lean) constructs a comparison family if the arithmetic graph estimates already hold on the original smooth model. The parameter space is a point. Only the first power needs to match an actual variation. [Formal boxes](ZilberPink/BoxFamily.lean) with additive labels verify the remaining abstract laws without asserting such additivity for joint Hodge groups. [PointComparison](ZilberPink/PointComparison.lean) constructs a family for **every** point on a smooth base by using the constant structure at that point on an arithmetic affine line. In particular, all irreducible inputs on a smooth stable curve in ranks at most three admit comparison families.

## Finitely many tests per base and rank

[Character transfer and fixed-base finiteness](MONODROMY.md#how-this-reduces-the-arithmetic-tests) reduce arithmetic finiteness on all joint powers to tests on finitely many variations of each rank. The condition concerns finite sets of optima. It does not require their arithmetic descent.

## An obstruction from a fixed factor

[The fixed-factor test](ZilberPink/ZFOptimum.lean) assumes a smooth model stable over the algebraic numbers and a variation $V$ with full monodromy Lie algebra and $a_V(S)>\dim S$. Then there exists $u\in S$ such that the variation $W=\underline{V_u}\oplus V$ has a proper optimum in $S$ that is **not defined over the algebraic numbers**. For this $W$ the graph estimates on $S$ fail for every choice of costs.

The [two orbit computations](ZilberPink/ZFFreeze.lean) give

$$
a_W(S)=a_V(\{u\})+a_V(S),\qquad a_W(\{u\})=a_V(\{u\}).
$$

The constant summand has trivial loop action. Full monodromy on the moving summand supplies independent directions there. At $u$ the two Hodge structures agree. Thus the point has smaller defect than the whole space and lies in a proper optimum. Choose $u$ with arithmetic closure equal to the whole space. No proper subvariety containing it can descend in these coordinates. On a curve with $a_V(S)\ge2$, the point $u$ is numerically atypical for its own $W$ for **each** $u$.

This is an implication. The file does not construct an initial $V$ with the two stipulated properties. The variation $W$ changes with $u$. The result explains why the arithmetic estimates must be applied on the specified auxiliary model before allowing arbitrary complex pullbacks. It gives no infinite family of optima of a single variation.

## What still has to be constructed

[EZP, Theorem 7.6(i)–(ii)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L2831-L2862) is a major input in the manuscript. The Lean project still needs **short Hodge bases when the arithmetic input has subpower cost, and a representative with the required gap and Lie comparison**. The ordinary argument obtains nearby representatives in the identity fiber from a displaced point on the comparison graph with a gap and the Lie bound. Obtaining that point is open in the required generality.

The construction from a local comparison matrix leaves open the existence of suitable patches for the manuscript’s path-geometric realization. The [affine comparison](AFFINE.md) constructs the enlargement and its tangent equations from more concrete sampling and Lie hypotheses. The bounded sheet, simultaneous sampling and separation, representative and marked size estimates are still needed. The [low flag tests](ZilberPink/PrecisionFlagTests.lean) need fixed integral coordinate expressions and estimates at the reference frames. The library has no construction of a `PrecisionInput` from an arbitrary variation.

The sampling interface tests a list of equations and lifting conditions. It does not require the affine coordinates of an abstract witness to be those of an arithmetic graph. The auxiliary variation has one pure weight. The change of weights above preserves joint orbit dimensions. It gives no arithmetic estimates for the new variation. The high-power laws are proved for the pure variations above. The costs and representatives have no general construction from the systems in §§2–7. The [geometry of the regular locus](GEOMETRY.md) now removes the analytic-cover hypothesis even for the possibly singular arithmetic envelope. For the hypotheses on the original base and the comparison with the usual Hodge-theoretic formulation see [SCOPE.md](SCOPE.md).

## Transporting height estimates through representations

Fix a complex linear map `L` between two matrix spaces. Consider the subspace of maps `F` such that for every integral matrix `A`, every rational complex linear subspace containing `L A` also contains `F A`. Field automorphisms preserve this subspace of maps and it contains `L`. An [integral basis](ZilberPink/ComparisonImagesLinear.lean) of it works simultaneously for all `A`. Consequently, if a space has integral generators bounded entrywise by `B` and its image by `L` is rational, the image has integral generators bounded by `C B`, with `C` independent of the space. See [bounded spans](ZilberPink/ComparisonImagesSpan.lean) and the [polynomial bounds for Hodge tensor bases](ZilberPink/ComparisonImagesHeight.lean). Rationality of `L` itself is unnecessary.

[LocalLinearLieImage](ZilberPink/ComparisonImagesLocal.lean) requires that near each point, in fixed flat markings, one fixed complex linear map take the Lie algebra of each source point group onto that of the target. A local Hodge representation has this property, including between systems of different weights. On a smooth irreducible base the intrinsic height of the target on `Z` is polynomially bounded in the intrinsic height of the source, uniformly over all `Z` meeting a given [classical compact set](ZilberPink/ComparisonImagesCompact.lean). The proof finds points arbitrarily close to the intersection where both groups have maximal dimension on `Z`. It works when the intersection is singular. At **every** point where the target group dimension is maximal on such a `Z`, [one integral isometry](ZilberPink/ComparisonImagesMarking.lean) into any prescribed reference polarization gives [short integral bases](ZilberPink/ComparisonImagesBases.lean) of the complex Hodge spans in all tensor formats. The exponent may depend on the format.

[Height comparison](ZilberPink/ComparisonImagesConclusion.lean) thus transfers on compact bases. For the height bound just on arithmetic optima one can use a local Hodge representation and a compact set meeting all target optima. For the [endomorphism variation](ZilberPink/ComparisonImagesEnd.lean) the adjoint of an integral marking gives a direct polynomial bound, so height comparison transfers on noncompact bases too.

## Dyadic tests for elliptic sums

For a system with marked elliptic blocks on a smooth irreducible stable base, [invariant detection](ZilberPink/ComparisonImagesDetection.lean) holds on sequences of arithmetic subvarieties of full period rank whenever the chart cost grows subpolynomially in a scale tending to infinity along the ultrafilter. It also holds without full rank given a subpolynomial bound for the frozen matches. One sequence of generic markings into any prescribed reference polarization works for every fixed coefficient degree and every precision sequence. The group used here is the full integral dyadic group of the marked point group. The theorem makes no assertion of detection by an actual Galois image.

The [polynomial determinant bound is equivalent to height comparison on the Legendre cube](ZilberPink/ComparisonImagesElliptic.lean). Either would imply height comparison for all [external powers](ZilberPink/ComparisonImagesPowers.lean) of any finite sum of integral elliptic variations over a smooth stable base, with arbitrary smooth stable parameters. The determinant bound remains open here. To conclude `ComparedPowers` one must still supply measured patches and, on noncompact powers, the escaping-sector comparison. Independently of these open inputs, `ellipticSum_full_representation_bases` gives polynomial bounds in chart cost for any local linear Lie image of such a sum, on arithmetic subvarieties meeting a prescribed compact set where the sum has full period rank.

## Changes of lattice on noncompact bases

On a smooth irreducible base, [height comparison is equivalent to a simultaneous basis bound](ZilberPink/ComparisonLatticeBases.lean) in every tensor format at every point of maximal group dimension in every arithmetic subvariety. The exponents may depend on the format. The marking at each point is one integral isometry into the polarization of an [arbitrary fixed reference](ZilberPink/ComparisonLatticeReference.lean), shared across formats. For chart cost $B(Z)$ the bound has the form $(2+B(Z))^{N(m,k)}$.

Suppose two systems have the same weight and rank. At each point assume there is a rational invertible identification [intertwining the Hodge tori](ZilberPink/ComparisonLatticeTorus.lean) and taking one polarization to a nonzero scalar multiple of the other. The initial identifications and multipliers need not be locally constant. The one at a [jointly generic point](ZilberPink/ComparisonLatticePaths.lean) works after simultaneous transport of both systems along any path to the reference point.

An arbitrary integral marking may become nonintegral under a rational change of lattice. Inside the group of integral isometries of the source polarization, [finitely many corrections](ZilberPink/ComparisonLatticeFinite.lean) suffice to make the conjugates integral. Consequently every generic marking on every subvariety transfers to a generic marking of the target at the same point, with the [marked torus identification drawn from a single finite list](ZilberPink/ComparisonLatticeMarks.lean). The height loss is polynomial. In particular [height comparison is invariant](ZilberPink/ComparisonLatticeHeight.lean) under these polarized isogenies, without compactness. One common multiplier works on [sums of pullbacks](ZilberPink/ComparisonLatticeSum.lean), giving the equivalence also on [every external power](ZilberPink/ComparisonLatticePowers.lean), including rational changes of lattice retaining the reference polarization. This equivalence does not establish the height estimate for an arbitrary initial system.

## Intrinsic heights of local Hodge quotients

On a smooth irreducible base let `W` be a local rational linear Hodge quotient of `V`. Then for any fixed reference marking there is an exponent $d$ such that
$$
W.\mathrm{intrinsicHeight}(Z) \le (2+s.\mathrm{height})^d
$$
for every subvariety $Z$ and every generic marking $s$ of `V` on $Z$ into that reference. There is **no compactness assumption**. The [height theorem](ZilberPink/ComparisonTensorHeight.lean) transfers the marked height test on the source to a polynomial bound on the target's intrinsic height for all arithmetic subvarieties. The latter controls self-pairings. A global polynomial coordinate bound on a noncompact target is a separate question.

One quotient from a [jointly generic reference](ZilberPink/ComparisonTensorPath.lean) intertwines the Hodge tori of both transported fibers along every common path. A [rational section](ZilberPink/ComparisonTensorSection.lean) can be chosen to intertwine them too. The [rectangular tensor maps](ZilberPink/ComparisonTensorRect.lean) act on both indices of the padded words and transport the [Hodge vectors](ZilberPink/ComparisonTensorVectors.lean). The denominator of the projection is fixed in each format. The section, whose denominator can vary, is needed only to [prove spanning](ZilberPink/ComparisonTensorQuotient.lean).

For positive definite metrics $PC$ and $QD$ and a map $L$ satisfying $LC=DL$, the squared operator norm is bounded by $\operatorname{Re}\operatorname{tr}(P^{-1} L^* Q L)$. The [trace bound](ZilberPink/ComparisonTensorTrace.lean) follows by passing to orthonormal coordinates and using the Frobenius norm. The Weil operators $C,D$ drop out by cyclic invariance of trace. This [bounds the target polarization lengths](ZilberPink/ComparisonTensorMetric.lean) uniformly, even for degenerating splittings. On the source, [lengths in just the format selected for the target](ZilberPink/ComparisonTensorLengths.lean) suffice. When the selected formats coincide, the loss in intrinsic height is at most a constant factor. In particular the [intrinsic heights for a change of reference lattice and polarization](ZilberPink/ComparisonTensorLattice.lean) are comparable in both directions, even for different admissible polarizations that are not proportional.

The estimates apply to [Hodge quotients of the endomorphism system](ZilberPink/ComparisonTensorMoving.lean), including its moving monodromy Lie system, and unconditionally to such quotients of elliptic sums on full-period-rank arithmetic subvarieties. [Block diagonal endomorphisms](ZilberPink/ComparisonTensorBlocks.lean) transport the argument to [every external power](ZilberPink/ComparisonTensorPowers.lean). On a stable base [arithmetic joint finiteness](ZilberPink/ComparisonTensorTests.lean) follows if marked height comparison holds on the original ordinary powers and the interior drop-jet and optimal boundary tests hold on the corresponding moving powers. For integral elliptic sums the initial height premise can be replaced by height comparison on the Legendre cube. These jet, boundary and general arithmetic height premises are open in the library.

## Comparing moving heights by the matrices of loops

Let `V` and `W` be variations on the same smooth irreducible base. Suppose a complex linear map of matrix spaces takes the matrix of every loop for `V` at one marked point to the matrix of that loop for `W`. This holds, for example, by [trace separation](ZilberPink/MRTrace.lean) if the traces of corresponding loops agree, or if there is a complex intertwining injection of the second loop representation into the first. The weights need not agree.

The [Lie surjection](ZilberPink/ComparisonTraceAction.lean) now works without a full-monodromy assumption. In fact any dominant regular homomorphism between rational matrix groups has a local analytic section at the identity, even for disconnected source and target. The [principal open argument](ZilberPink/ComparisonTraceOpen.lean) chooses a nonempty open part of the target with prime vanishing ideal. Dominance on that part permits a generic section centered *over the same part*. [Translation to the identity](ZilberPink/ComparisonTraceLift.lean) and differentiation give the assertion.

The two moving Lie systems have weight zero. Applying the surjection to their loop actions, comparing the resulting Hodge systems and using the bracket on each gives a [local rational linear Hodge quotient](ZilberPink/ComparisonTraceQuotient.lean) of the first moving system onto the second. Thus the second moving system is a quotient of the endomorphism variation of `V`. Equal traces give equal moving orbit dimensions on every subvariety. The constant summands can still differ. [Arithmetic joint finiteness](ZilberPink/ComparisonTracePowers.lean) passes along any such linear comparison on a stable base. Marked height comparison on an external power of `V` bounds intrinsic heights on the matching external power of the moving system of `W`. For each fixed base and rank [finitely many characters](ZilberPink/ComparisonTraceFinite.lean) suffice, and one can prove the height and jet estimates on different systems with the given character.

[The point criterion](ZilberPink/ComparisonTraceRational.lean) requires no external powers as hypotheses. On each rational affine principal open and for each rank take the existing finite list of moving test representatives. For each representative and each arithmetic input one may use the moving adjoint of another system with the same loop traces for the interior drop-jet and escape tests. For the height test one may use any source of a linear comparison of loop matrices onto this other system. Only arithmetic points of the input with an orbit drop of at least two for the representative need be measured. [`MarkedPointBits`](ZilberPink/ComparisonTracePoints.lean) asks that, in one fixed reference polarization, some generic marking at each such point have height at most $2^{H(b)}$ at chart budget $b$, with $H(b)^j\le b$ eventually for each positive integer $j$. This yields `RationalPointTest` conditionally. The general estimates on these marked heights, the interior jets and escape remain to be supplied.

## Fiberwise comparisons and optimal subvarieties

Fix two variations `V` and `W` on the same smooth irreducible model. At a point $x$, [`V.RepresentsAt W x`](ZilberPink/ComparisonAdjointPointwise.lean) asks for a regular rational homomorphism on the point group of `V` carrying the Hodge operators to the corresponding operators of `W`. The map can depend on $x$. Suppose this holds on a **nonmeagre set for the classical topology**.

Then [every optimum for `W` is an optimum for `V`](ZilberPink/ComparisonAdjointFiniteness.lean) relative to the same family of subvarieties. This only concerns the defect given by orbit dimension minus source dimension. Finiteness on closed inputs passes from `V` to `W`. On stable models arithmetic joint finiteness passes too. As an unconditional application, for a source sum of elliptic variations of generic orbit dimension at most two, any such target of arbitrary rank and weight satisfies the period-locus conclusion on regular pullbacks. For finiteness on one closed input the bound of two need only hold on its components.

The differential of a group representation [commutes with field automorphisms on the source Lie space](ZilberPink/ComparisonAdjointDerivative.lean). Apply Lie surjectivity to the closure of the graph. For a representation specified throughout each local patch, differentiation gives [rational linear quotients](ZilberPink/ComparisonAdjointQuotient.lean) of the generic adjoint systems. The [generic and moving adjoints](ZilberPink/ComparisonAdjointSystems.lean) of the target are quotients of the source endomorphism system. For representations given only at individual fibers, avoid the [countable union of proper special subvarieties](ZilberPink/ComparisonAdjointGeneric.lean) for the two systems and the joint generic adjoints. At one simultaneously generic point the differential intertwines the adjoint tori. Its rational graph propagates, giving the required local quotient of the generic adjoints. The generic adjoints have the same orbit dimensions as the original systems on all subvarieties.

The source may itself vary if the representations at the selected points factor through its **moving Lie system**. [`exists_fixed_source`](ZilberPink/ComparisonAdjointCharacters.lean) keeps any prescribed property of the sources and selects one source representing the target on a nonmeagre set. Ranks, weights and choices of reference point may vary. The proof uses finitely many trace characters at each rank and the comparison of the corresponding moving systems.

[The resulting height and rational point criteria](ZilberPink/ComparisonAdjointTests.lean) use the height of a generic source marking to bound the intrinsic height of the full target adjoint. For the moving representatives in the rational test, the full and monodromy Lie spaces agree. Each eligible height source must control the **whole set of exceptional arithmetic points of the input**, with constants allowed to depend on the source. The condition that these sources represent the given system is only imposed on a nonmeagre set. The jet and escape estimates remain separate hypotheses.

## Arithmetic point budgets under regular pullback

A fixed regular map between irreducible stable models takes arithmetic points of chart budget $b$ to points of budget at most $(2+b)^e$ **whenever the image points are arithmetic**. The exponent depends on the models and the map. Neither dominance nor algebraicity of the coefficients of the map is required. On a finite open cover use the [cost of an algebraic value of a complex rational function](ZilberPink/ComparisonPullbackCost.lean) and then [combine the coordinate fields](ZilberPink/ComparisonPullbackImage.lean).

Consequently the [subpower bit estimate on marked point heights](ZilberPink/ComparisonPullbackPoints.lean) passes to a regular pullback on the selected arithmetic points. Equivariance for the actions of field automorphisms fixing the algebraic numbers suffices to ensure the images are arithmetic. [The finiteness and descent criterion](ZilberPink/ComparisonPullbackTests.lean) permits measurement of the exceptional points on another stable model, using either a loop comparison or rational representations on a nonmeagre set. The target has full monodromy at the Lie level, and the interior and escape hypotheses concern its moving adjoint.

## The arithmetic envelope of a regular image

Let $f$ be a fixed regular map of smooth irreducible stable models, with arbitrary complex coefficients. For an arithmetic subvariety $Z$ of chart budget $b$, the smallest arithmetic subvariety containing $f(Z)$ has [chart budget at most $(2+b)^e$](ZilberPink/ComparisonClosureBound.lean). The exponent is uniform in $Z$. Neither dominance nor properness is required. The proof is non-effective.

Take a point of $Z$ that is generic over the algebraic numbers both in the source and for its image. Spread the graph of $f$ over a fixed coefficient parameter. At a scale growing faster than every fixed power of the source budget, the [arithmetic components through the joint samples](ZilberPink/ComparisonClosureSample.lean) [project dominantly](ZilberPink/ComparisonClosureProjection.lean) to the components at the individual samples. The source component equals $Z$. The entire joint component lies over the arithmetic closure of the parameter and satisfies the equations of the spread. The [constraint on its fiber at that parameter](ZilberPink/ComparisonClosureFiber.lean) forces the target projection into the arithmetic envelope. Genericity gives the other inclusion.

[Marked height comparison passes to the pullback](ZilberPink/ComparisonClosureHeight.lean) if the generic group dimension is unchanged on taking each image’s arithmetic envelope. In particular this applies to equivariant maps. [Height comparison on every ordinary external power](ZilberPink/ComparisonClosurePowers.lean) is equivalent to comparison for every finite sum of equivariant regular pullbacks on stable models. The exponents may depend on the powers. A loop comparison or Hodge representations on a nonmeagre set then give [height comparison on all powers of the moving adjoint](ZilberPink/ComparisonClosureMoving.lean) of a second system. Interior and boundary jet estimates for that moving system remain hypotheses of the corresponding finiteness theorem.

### Transferring height comparison to the entire represented variation

For two variations on the same smooth irreducible base, a local rational Hodge representation from the first to the second need not specify a common global marking. [ComparisonTransportPath](ZilberPink/ComparisonTransportPath.lean) proves that at a suitable fixed reference a single rational group homomorphism intertwines the two Hodge tori transported along **every** path to that reference. The proof continues each matrix identity along the path, using real analyticity in smooth coordinates. The variations can have different weights and polarizations.

On a model stable over the algebraic numbers, [ComparisonTransportSector](ZilberPink/ComparisonTransportSector.lean) proves that any generic point of an arithmetic subvariety admits an actual path to a prescribed reference along which its marked basis height is at most its intrinsic height times a fixed power of two plus the chart cost. [ComparisonTransportHeight](ZilberPink/ComparisonTransportHeight.lean) uses this path for both variations. The target intrinsic height is bounded by a fixed power of the sum of two, the chart cost and the source intrinsic height. The height comparison therefore passes to the entire represented system and to every fixed external power. The constants may depend on the variations and the power. Obtaining the arithmetic estimate for a source system is a separate obligation.

### When pointwise Hodge representations extend

For two variations on one smooth irreducible base, [ComparisonGraphGerm](ZilberPink/ComparisonGraphGerm.lean) proves that local rational representations intertwining their Hodge tori exist if and only if such a representation exists at each point of some nonmeagre set in the classical topology. The initial representatives may vary arbitrarily. The proof uses the countability of rational groups in the space of block matrices and recovers the represented torus from the polynomial closure of a graph. It then continues the resulting identity along paths. In equal weight, [ComparisonGraphJoint](ZilberPink/ComparisonGraphJoint.lean) shows that one fiber at which the direct sum has maximal point-group dimension suffices.

This gives height comparison for the entire represented variation on a stable model and for every external power when the source has the corresponding estimates. [ComparisonGraphSources](ZilberPink/ComparisonGraphSources.lean) allows the source to vary, in arbitrary rank, **if the pointwise representations are supplied by its moving adjoint**. Finiteness of trace characters at each rank then allows selection of one source. It also gives transfer from finite lists of arithmetic pullbacks of a measured variation on another stable base.

## Quantitative reductions for arithmetic points

### Inverting the height comparison at full monodromy

A local rational Hodge representation between two variations with **equal generic Lie dimensions** induces an isomorphism on the generic Lie spaces. [ComparisonInversePath](ZilberPink/ComparisonInversePath.lean) uses a linear left inverse for the differential. It recovers the source point Lie spaces, simultaneously for all paths to a generic reference point. In particular the two systems satisfy the [same height comparison on a stable base](ZilberPink/ComparisonInverseLie.lean). This argument needs no inverse homomorphism of algebraic groups.

[ComparisonInversePowers](ZilberPink/ComparisonInversePowers.lean) gives an equivalence of the height tests on external powers between a system with full monodromy Lie algebra and its moving adjoint. The power with $k$ slots has monodromy Lie dimension $k$ times the original dimension, also when no fullness is assumed. A linear comparison of loop matrices thus transfers all height tests from any source to a target with full monodromy Lie algebra. [ComparisonInverseFinite](ZilberPink/ComparisonInverseFinite.lean) gives a common finite set of representatives for the single height test, the tests on all powers and arithmetic joint finiteness in any prescribed family of full systems of fixed rank on a fixed stable base. Exponents can still depend on the system and the power.

The same transfer works for the [subpower bound on bits at arithmetic points in any selected subset](ZilberPink/ComparisonInverseBits.lean). There is an additional term logarithmic in the chart budget. [ComparisonInverseTests](ZilberPink/ComparisonInverseTests.lean) applies this to the rational point test. Interior jets and the escape condition are required of the full system. Only arithmetic points of the given input where its orbit dimension drops by at least two require a bit estimate. A different system may supply this estimate through a linear comparison of loop matrices or rational representations on a nonmeagre set. The quantitative estimate on that source and both jet conditions still have to be proved.

### Reducing the point height estimate to varying punctured planes

[QuadraticSliceAll](ZilberPink/QuadraticSliceAll.lean) chooses an algebraic
origin and direction on any nonempty principal open of positive-dimensional
complex affine space. Through every point `x` there is a regular map from a
punctured plane, surjective on fundamental groups. Its formula is
`q + n t u + t² (x − q − n u)`. The values at 0 and 1 are `q` and `x`.
After rescaling, the quadratic coefficient is small enough for finitely many
generating loops of the original line to deform inside the open set.
[QuadraticSlicePoles](ZilberPink/QuadraticSlicePoles.lean) controls the field
of the deleted parameters, and [QuadraticSliceBudget](ZilberPink/QuadraticSliceBudget.lean)
bounds their number independently of `x`. For an arithmetic equation and
a point of chart budget `k`, each deleted value has a degree and logarithmic
height budget polynomial in `k`. The proof uses a dyadic dilation.

[QuadraticSliceVariation](ZilberPink/QuadraticSliceVariation.lean) proves
exact preservation of the intrinsic height at a point under regular
pullback. Surjectivity on loops preserves full monodromy Lie, the generic
orbit rank of a full variation, and the moving tests. Therefore at 0
the pulled-back systems have a common splitting, polarization and exact
integral monodromy subgroup. [QuadraticSliceHeight](ZilberPink/QuadraticSliceHeight.lean)
formulates a uniform subpower bound on the logarithm of intrinsic height at
1, restricted to moving variations and drops of orbit rank by at least two.
[QuadraticSliceReduction](ZilberPink/QuadraticSliceReduction.lean)
shows this *hypothesis* supplies the point height witnesses in all dimensions.
The punctures and variations vary even for a single fixed original system.
An estimate on each individual plane with uncontrolled constants does not
give the required uniformity. The rational point test still requires both
the interior jet test and the escape test on the original rational bases.

### Finiteness for each fixed height budget

[PointedLoopFinite](ZilberPink/PointedLoopFinite.lean) proves finiteness
of the **actual matrix representations** of the fundamental group
when the smooth base, origin, rank, weight and Weil metric at the
origin are fixed. Full monodromy is unnecessary here. The proof
uses the finite list of characters. For rationally isomorphic
systems of the same weight, joint monodromy normality makes the
isomorphism intertwine the Weil adjoints of individual loop matrices.
Consequently the trace of a loop matrix times its adjoint is unchanged.
The fixed positive metric bounds the entries by that trace, and
integrality gives finitely many choices on a finite generating set.

For full monodromy and a prescribed label, polarization and splitting
at the origin, [PointedLoopFunctions](ZilberPink/PointedLoopFunctions.lean)
deduces finiteness of the possible **functions** sending each point
to its intrinsic height. It uses equality of the transported tori
for equal loop representations. The individual functions need not
be bounded by this argument.

[PointedLoopSets](ZilberPink/PointedLoopSets.lean) combines the result
with Northcott finiteness for the deleted parameters. Thus the
punctured-plane test at 1 has a finite set of height values at each
fixed budget. [PointedLoopBits](ZilberPink/PointedLoopBits.lean)
defines the least common binary exponent `movingBits`, including
zero for an empty set. The uniform height input is equivalent to
subpower growth of this integer function. The growth estimate
remains open.

## Real affine representatives

In the [affine representative construction](AFFINE.md#affine-representatives-with-gap), assume the starting tuple has negligible imaginary parts. [LowRealResidue](ZilberPink/LowRealResidue.lean) gives representatives **real at every index**, negligibly close coordinate by coordinate. For every varying low-height polynomial, negligible evaluation on the original tuple is equivalent to eventual vanishing on the new tuple, or to eventual membership in its prime ideal. Eventuality is along the given ultrafilter and may depend on the polynomial sequence. [Nearby roots over an independent tuple](ZilberPink/LowRealUnique.lean) agree eventually. Apply the gap lemma to the tuple with both roots adjoined and test their difference. This works with the conjugate polynomial, even if the chosen equation has nonreal coefficients.

For **fixed** polynomials a [second construction](ZilberPink/RealScaleRepresentative.lean) permits arbitrary complex coefficients. It lifts roots over the ring of moderate sequences modulo negligible ones. [On a smooth real chart of the residue locus](ZilberPink/RealScaleCountable.lean), Baire’s theorem gives a single real solution avoiding a prescribed countable family of polynomials nonzero in the residue. This single solution need not be close to a prescribed sample. The [modular application](CM.md#algebraic-slopes-at-infinity) uses it for all algebraic slopes at once. Neither construction forces a representative to stay on an arbitrary analytic period graph.
