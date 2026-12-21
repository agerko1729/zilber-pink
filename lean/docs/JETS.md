# Orders of vanishing and the arithmetic comparison

The [period guide](PERIOD.md) explains why a uniform linear bound on the mean order of vanishing would force full rank. This page describes the converse, a way to move the test to another center, and the part of the arithmetic estimate proved for lattices over the dyadic integers. **The required bound for the comparison map is still open.**

For polynomial bounds on a varying dyadic representation, and a reduction of the intrinsic Hodge height bound to tests on tensor lines, see the [height guide](HEIGHT.md).

## The rank test is equivalent to the jet test

Assume the comparison takes place at an interior point of a smooth stable model and the representative satisfies the [group containment condition](../ZilberPink/ABJRank.lean). The jet bound, the rank bound and negligible displacement in the group then imply one another. At the level of a variation [the two tests are equivalent](../ZilberPink/ABJCondition.lean) with the same intrinsic height and low section hypotheses. This holds on noncompact bases too. Interior tests do not address sequences escaping to the boundary.

Here is why full rank suffices. Near the identity an analytic map into the point group with differential of full rank admits a [local section on the group](../ZilberPink/ABJSection.lean). A product of at most $r^2$ conjugate Hodge tori has Zariski dense image in the point group for rank $r$. Join the identity to any point of that product by a [rational curve](../ZilberPink/ABJWord.lean). After clearing denominators its coordinate degrees are at most $D=(r^2b+1)(2r^2+1)$, where $b$ is the character degree for the fixed Hodge labels.

If a polynomial of degree at most $l$ vanishes on the germ to order greater than $Dl$, the cleared restriction to each such curve vanishes identically by the [univariate degree test](../ZilberPink/ABJOrder.lean). Density gives [vanishing on the whole group](../ZilberPink/ABJBound.lean). Thus full rank bounds even the largest order, on one eventual set for **all** degrees and truncations. Deducing rank from the mean bound uses [one finite test](../ZilberPink/ABFRank.lean) at a time.

## Changing the center of a jet test

On a smooth model stable over the algebraic numbers, fix a sequence tending to an arithmetic patch center and a [gap representative](../ZilberPink/ABIWeight.lean) satisfying group containment. For each **fixed** polynomial degree and truncation order, the dimensions of the filtration steps and their total weight eventually agree for any two such representatives. The statement allows the eventual set to depend on the degree and order.

The proof differentiates the normalized discrepancy $\Theta(t)=\phi(t)^{-1}\phi(0)$. Its initial value is the identity. Its differential equation uses the frame matrix in the affine coordinates and the algebraic connection. The inverse Jacobian of the implicit equations gives the velocities on lines through the origin. An integer grid in the free ambient directions tests all derivatives below the truncation order. This choice works even with a nonrational coordinate basis. Clearing denominators gives a low polynomial matrix for the filtration in the generators given by restrictions of monomials. Its rank is the codimension in the space of functions on the group, including when there are relations among the monomials.

Minors that vanish at the representative vanish on its prime eventually. Thus its weight is [minimal](../ZilberPink/ABIAuxiliary.lean) among admissible auxiliary centers on that prime using the same equations, rational differential equation and group for the normalized discrepancy. The auxiliary centers need no gap. One may also use [actual discrepancy germs](../ZilberPink/ABINearby.lean) arbitrarily near the representative, with other implicit coordinates defining the same prime. The upper bound still needs a single constant independent of degree and order. The arithmetic existence and size estimates for such centers remain separate obligations.

## Separating translates on dyadic lattices

This calculation follows the mean jet order argument in [OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L12102-L12250). Let $E$ be free of rank $q$ over $\mathbf Z_2$ with a group action and a linear form $e$. Suppose the translates of $e$ have zero common kernel. Let $L$ be their span in $E^\vee$. By the local basis theorem and Nakayama's lemma, [existence of translates](../ZilberPink/ABGOrbit.lean) gives $q$ group elements whose rows form a basis of $L$. [Smith normal form](../ZilberPink/ABGIndex.lean) gives $[E^\vee:L]=[L^\vee:E]=2^t$ for some $t$, with $2^tL^\vee\subseteq E$ and $[E:2^tL^\vee]2^t=2^{tq}$. Bounds on $t$ follow from a [nonzero minor](../ZilberPink/ABGMinor.lean) or a [bound on the common kernel modulo a power of two](../ZilberPink/ABGKernel.lean). No uniform estimate on $t$ is assumed for separation.

The same $q$ translates give [bijective coordinates](../ZilberPink/ABGBand.lean) on $L^\vee/2^jL^\vee$ for every $j$. The kernel of the action modulo $2^m$ has [index at most $2^{mq^2}$](../ZilberPink/ABGLevel.lean). Agreement on this action suffices for [transport on all bands](../ZilberPink/ABGCopies.lean) of widths $j\le m$, also with several copies of the lattice. For an integral dyadic matrix representation, take [polynomial functions of degree at most $d$ on its image](../ZilberPink/ABGMatrix.lean), right translation and evaluation at the identity. Separation is automatic. Identifying this lattice with the quotient by equations of a larger locus uses [containment and polynomial density through degree $d$](../ZilberPink/ABGDensity.lean).

[Measurements](../ZilberPink/ABGMeasure.lean) specifies two inequalities. Jointly injective admissible tests bound the source measurement by the sum of the measurements of their images. In each packet the sum of the graded evaluation measurements is bounded by the target measurement. [Finite filtrations](../ZilberPink/ABGCount.lean) satisfy these laws with logarithms of cardinalities. A [product subgroup model](../ZilberPink/ABGModel.lean) also satisfies packet comparison by construction. In an arithmetic application, [Packets](../ZilberPink/ABGPacket.lean) requires admissibility and a single matching marking per translate comparing every band. The separate `SizeBounds` supplies arithmetic estimates for the source and targets and a nonnegative index term $I$. Write $\ell$ for the length factor in the source bound and $C$ for the bound on the errors. Together they give $\ell w+I\le4Cdq$. The arithmetic construction of packets, size estimates and identification of $w$ with the jet weight remain inputs here.

## Geometric monodromy and dyadic polynomial density

On a smooth irreducible base let $G_x$ be the [generic group in the lattice at $x$](../ZilberPink/GenericMarking.lean). The [intersection](../ZilberPink/ABLGeometric.lean) of integral points of $G_x$ with based topological monodromy has finite index in the monodromy image. Its integral matrices give a [dyadic representation](../ZilberPink/ABLDense.lean). Taking the [closure in the group of units](../ZilberPink/ABLClosed.lean) gives the compact subgroup `V.dyadicGroup hs x`. Its matrices satisfy every rational polynomial equation of $G_x$. These constructions use the given variation alone.

Assume [full infinitesimal monodromy](../ZilberPink/ABATorus.lean) at one reference point. At **every** reference point $x$, the integral loop matrices detect all polynomial relations on $G_x(K)$ over **any** characteristic-zero field $K$. Here [the locus $G_x(K)$](../ZilberPink/ABLLocus.lean) consists of invertible matrices satisfying the rational equations of $G_x$. [Decomposing coefficients over $\mathbf Q$](../ZilberPink/ABLPolynomials.lean) allows the test polynomial to have arbitrary coefficients in $K$. [Finite-index subgroups](../ZilberPink/ABLFinite.lean) give the same test. Over $\mathbf Q_2$ the [compact dyadic group](../ZilberPink/ABLGroup.lean) detects precisely the relations on $G_x(\mathbf Q_2)$. This density is in the Zariski sense. The compact group is the $2$-adic closure of the indicated loop matrices. The results assert no $2$-adic density in all of $G_x(\mathbf Q_2)$.

At points of maximal group dimension the generic group equals the point group. At a point with smaller group the theorem still concerns the transported generic group. A subvariety with smaller monodromy has no corresponding density conclusion here. The construction supplies a geometric group. It does not identify the image of a Galois representation, construct arithmetic returns, or compare their measurements.

For every degree $d$, [the dyadic lattice rank](../ZilberPink/ABLDimension.lean) on this compact subgroup equals the dimension of the complex space of group polynomials used in the jet test. The proof compares [evaluation on integral samples](../ZilberPink/ABLEvaluations.lean) and [restriction from the complex group](../ZilberPink/ABLRestriction.lean). Separately, for **any** rational group and any dyadic matrix representation satisfying its equations in $\mathrm{GL}$, [the dyadic rank is at most the complex dimension](../ZilberPink/ABLBounds.lean). This follows from [a monomial basis](../ZilberPink/ABLBasis.lean) and [descent of relations](../ZilberPink/ABLRelations.lean). Thus [packet comparison and size bounds](../ZilberPink/ABLJets.lean) imply the complex linear jet bound without a density premise, provided the source estimate uses the complex jet weight and the rank of that dyadic lattice. Proving this estimate remains a separate arithmetic task.

## Index bounds and the shift of the orbit lattice

Fix an integral dyadic representation on a free lattice of rank $q$ and a linear form whose translates separate on **every finite-index subgroup**. [A congruence subgroup](../ZilberPink/ABQLevel.lean) acts by operators $g=1+4T$. If a subgroup of index $N$ is given, some $1\le m\le N$ has $g^m$ in that subgroup. [Expansion](../ZilberPink/ABQPower.lean) gives $g^m=1+2^{s+2}U$ with $2^s\le m$ and $U\equiv T$ modulo $2$ in $\mathbf Z_2[T]$. [Nakayama's lemma](../ZilberPink/ABQAdjoin.lean) gives $\mathbf Z_2[U]=\mathbf Z_2[T]$. [Cayley–Hamilton](../ZilberPink/ABQOperator.lean) bounds the denominator needed to recover $g$ from $g^m$. Consequently a [single constant $t$](../ZilberPink/ABQRows.lean) for the original action gives a clearing exponent $(\lfloor\log_2 N\rfloor+2)q+t$ on the dual lattice. The [index of the enlargement](../ZilberPink/ABQTransfer.lean) is at most $2^{(2q+t)q}N^{q^2}$.

[Full infinitesimal monodromy](../ZilberPink/ABQMonodromy.lean) gives the required separation for any fixed degree $d$ in any fixed reference lattice. The bound transfers through the common polynomial quotient to a supplied dyadic representation satisfying the generic group's equations, with $N$ the index of the intersection of its image and the geometric loop image in the latter. If a group with a homomorphism to a Galois group initially contains the geometric matrices in its dyadic image, [restriction to a finite intermediate field](../ZilberPink/ABQExtension.lean) gives $N$ at most the field degree. [The lattice index](../ZilberPink/ABQField.lean) then satisfies a polynomial bound in the degree, provided the restricted image satisfies the generic group equations. If the geometric matrices come from the kernel of the homomorphism to the Galois group, the bound is independent of the field. For $N\le k^a$ a [common digit shift](../ZilberPink/ABQUniform.lean) of bounded length in units of $\log_2 k$ clears all these enlargements at $k$. When the index bound is [subpower in $k$](../ZilberPink/ABQSubpower.lean), the normalized length tends to zero and the number of markings at such widths is subpower as well. The constant is for the fixed action. The argument does not give a uniform initial exponent as the subvariety and its generic group vary.

## The lower bound with the actual index

Let $I$ be the index of the enlargement and $s$ any shift clearing it. The [upper piece](../ZilberPink/ABQShift.lean) has order $2^{sq}/I$. For a band of width $m$, [the matrix modulo $2^{s+m}$](../ZilberPink/ABQMark.lean) determines the full marking. Every finite marking in the compact closure is [realized in the original group](../ZilberPink/ABQRealize.lean), by density in the dyadic topology. In the geometric construction [one based loop](../ZilberPink/ABQLoop.lean) realizes the given marking on every shorter band.

[The size calculation](../ZilberPink/ABQOriginal.lean) uses the flag size rule on the original lattice, grading with zero loss on the bottom piece, and a cardinality upper bound on the top loss. These are measurement hypotheses. Subtracting the upper loss leaves the positive term $2\log I/\log k$ in the lower estimate. The [volume estimate](../ZilberPink/ABQVolume.lean) follows from Hadamard's inequality applied to integral spanning vectors. The [active graded weight](../ZilberPink/ABQWeight.lean) agrees with the sum of dimensions of the positive steps of the truncated jet filtration. Evaluation at the identity annihilates those steps. [Transfer to the jet bound](../ZilberPink/ABQJet.lean) uses a basis of the actual integral lattice, the gauge bound on projected monomials, the lower bound on dormant indices, the measurement rules and packet comparison. This proves the indicated calculation in the mean jet order argument of OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*. It leaves the Galois realization, arithmetic index and return estimates for varying subvarieties, and construction of the measured objects with the required properties open.

## Orbit estimates for varying actions

The argument follows “An integral bound for the span of an orbit” in OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, which credits Theorem 6.1 and Lemma 6.2 of OpenAI, *Monodromy and algebraic relations among periods*. In fixed rank $q$, the group, its action on $\mathbf Z_2^q$ and the integral starting row may all vary. Along an ultrafilter on the natural numbers, let $u$ tend to infinity and take a band width $m$ with $u\le 2^m$ eventually. A size $H$ is subpower if $H^b\le u$ eventually for every fixed natural number $b$.

[Invariant-subspace detection](../ZilberPink/ABWOrbit.lean) is an explicit hypothesis. Take a coordinate summand $D$ in any unimodular integral frame of subpower size, including the inverse. Suppose a stable subgroup $\Delta$ modulo $2^m$ lies in the reduction of $D$. Suppose some fixed $b>0$ works eventually for **every** nonzero integral character row on $D$ killing $\Delta$, in the sense that the $b$th power of its largest absolute coefficient exceeds $u$. Detection requires $D$ itself to be stable eventually. In Lean the subgroup is given by its inverse image in the dyadic lattice.

For a starting row of subpower size, [integer elimination](../ZilberPink/ABWChoice.lean) captures the common kernel on the band after a shift $j$ with $2^j$ subpower. [Bézout operations](../ZilberPink/ABWAdapt.lean) give bounded unimodular coordinates on the resulting saturation. [The intrinsic character inequality](../ZilberPink/ABWFiniteBand.lean) follows by extending rows to the ambient lattice. Detection then identifies this saturation with the full annihilator. [Passage to the quotient](../ZilberPink/ABWIndex.lean) bounds the orbit lattice’s index in its saturation by $2^{jq}$. [Complementary integral rows](../ZilberPink/ABWOrbit.lean) of subpower size form a basis of that saturation and [a basis over $\mathbf Q_2$](../ZilberPink/ABWField.lean) of the orbit span. [Separating actions](../ZilberPink/ABWShift.lean) admit a clearing shift of length $o(\log u)$. [Polynomial size bounds](../ZilberPink/ABWPolynomial.lean) follow for polynomially bounded starting rows if detection is available at every raised scale where $u$ becomes subpower.

[A proved case of detection](../ZilberPink/ABWGenerators.lean) uses generators whose pullbacks of integral rows have subpower size after scalar multiplication. It suffices that [words in suitably bounded projectively integral matrices](../ZilberPink/ABWMatrix.lean) are dense in each orbit in the dyadic topology. No arithmetic fundamental group, comparison isomorphism or such generating set for varying arithmetic images is constructed here.

## Integral structure on the group polynomials

On a rational matrix group the integer span of the restricted monomials of degree at most $d$ has [rank equal to the dimension of their complex span](../ZilberPink/ABTIntegral.lean). Integral independence implies complex independence by descent of the relation space. An integer basis therefore gives a complex basis whose integer span is exactly the specified lattice. Membership is equivalent to integrality of all coordinates. [In any Hermitian realization](../ZilberPink/ABTVolume.lean), if each monomial has length at most $k^D$ and $k>1$, the logarithm to base $k$ of the absolute determinant of this basis in orthonormal coordinates is at most $D$ times the rank.


### Hodge filtration on the polynomial quotient

The filtration induced from the padded tensors [depends only on the original flag](../ZilberPink/ABVIntrinsic.lean). Suppose the rational group contains the point group of the given splitting. Then right translation by the first split-torus parameter $u>1$ acts on the projected generators by $u^q$, where $q$ is their first Hodge index. Those generators may satisfy relations. The ones with index $q$ still span [the entire $u^q$ eigenspace](../ZilberPink/ABVFlag.lean). These spaces sum directly to the full quotient and the step at $p$ sums those with $q\ge p$. Conjugating both argument and value [fixes the integral lattice](../ZilberPink/ABVConjugation.lean). In weight zero this involution [exchanges the pieces at $q$ and $-q$](../ZilberPink/ABVOpposite.lean) for polarized input. The components of the quotient filtration thus have the Hodge symmetry for the specified lattice.

## The quotient metric and the open comparison

The model for this calculation is the [jet estimate in OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L11907-L12250). The preprint works in its own arithmetic setting. Here the [tensor estimate](../ZilberPink/ABRUniform.lean) holds for every complex tensor, without a Hodge type restriction. If the diagonal entries of the Weil form are at most $U\ge1$, the coefficient supremum norm and the Weil length each bound the other up to a factor $(CU)^{5mk}$. The two tensor indices are $m,k$. The constant $C$ depends only on the polarization in the fixed rank.

The [map from padded tensors](../ZilberPink/ABRRestriction.lean) onto polynomials of degree at most $d$ restricted to the group sends single coordinates to monomials. An orthogonal complement of its kernel gives a [quotient metric](../ZilberPink/ABRGauge.lean) that realizes the minimal length of a lift. For $T=(CU)^{5d}$ the [projected monomials](../ZilberPink/ABREvaluation.lean) have length at most $T$. Evaluation at the identity has norm at most $(r+1)^dT$ in rank $r$. The bounds are uniform [near an interior point](../ZilberPink/ABRInterior.lean) and of the form $u^{Dd}$ [on a fixed sector](../ZilberPink/ABRSector.lean) of depth bounded by a power of $u$.

[HasMeasuredBands](../ZilberPink/ABRSize.lean) specifies a sufficient set of identities and inequalities. It requires a dyadic action of the correct polynomial rank, admissible packets and measurements satisfying the source, grading, upper loss and target bounds. The source term uses the actual quotient volume and the weights of the jet and Hodge filtrations. This is an abstract numerical comparison. It does not assert that the dyadic action is the Galois action on a particular stalk. Under these hypotheses Lean bounds the mean jet order by $4Cd/\eta$ for a positive lower bound $\eta$ on active length. [Transfer from auxiliary centers](../ZilberPink/ABRAuxiliary.lean) requires common constants before the degree and order are fixed. The [local estimate](../ZilberPink/ABREstimate.lean) and [ordinary-power criterion](POWERS.md) leave the arithmetic construction that supplies the comparison open.

### A single order test on curves

On a stable smooth model of dimension at most one,
[`Variation.HasPointJetBounds.defined_point`](../ZilberPink/CurveJetDescent.lean)
proves that every point with a drop of at least two in orbit dimension
is defined over the algebraic numbers. This implication assumes the
local jet test. It needs neither a comparison at the boundary nor
a height estimate on varying Hodge classes.

The [test](../ZilberPink/CurveJetSingleton.lean) asks for arithmetic
patches and uses only convergent sequences of such points. At
arbitrarily high precision there must be a representative on which,
eventually whenever the low base component is the whole curve,
one degree and one positive order pass the
[inequality on jet codimensions](../ZilberPink/RationalJetSingle.lean).
Both integers may depend on the index. When the generic Lie
dimension is zero the inequality is omitted. The former bound
on mean orders implies this test. No small sections, containment
of the comparison germ in the group or representatives on the
horizontal graph have to be supplied.

The [parameter count](../ZilberPink/RestrictedJetFlags.lean) uses
an implicit inverse for two group actions on flags.
Only values where the normalized discrepancy belongs to the tested
group count, since its polynomial pullback is zero elsewhere.
[Arithmetic flag equations](../ZilberPink/RationalJetFlags.lean) and
the [generic real orbit](../ZilberPink/RationalJetDomain.lean)
supply the smaller rank bound and a polarized splitting. The
[resulting dimension inequality](../ZilberPink/RationalJetRank.lean)
excludes a full component on a curve. For a fixed point the remaining
singleton components give approximations at every scale.
[Separation at adjacent integer scales](../ZilberPink/SingletonDescent.lean)
forces these approximations to stabilize at the point itself.

The [finiteness implication](../ZilberPink/CurveJetFiniteness.lean)
also needs a polynomial bound for intrinsic heights on arithmetic
numerical exceptions and comparison for sequences of them escaping
the base. Compactness supplies the latter condition. The
[criterion](../ZilberPink/CurveJetCriterion.lean) gives the chosen
singular-locus conclusion for an arithmetic level preserving the generic Lie algebra. Assuming arithmetic
patches exist, the three conditions together are equivalent to
finiteness and arithmetic descent of the numerical exceptions.
In the reverse direction the full-component and escaping tests
eventually have no instances. This criterion does not establish
the required arithmetic estimates or assert descent for arbitrary
complex coefficients.

### One order test for a drop in orbit rank

For an arithmetic closed input in a smooth irreducible model stable over the algebraic numbers, [HorizontalJetFiniteness](../ZilberPink/HorizontalJetFiniteness.lean) proves finiteness and definition over the algebraic numbers of all optima under three conditions.

1. Near each point of the input, [arithmetic patches](../ZilberPink/HorizontalJetPatches.lean) admit a [jet test](../ZilberPink/HorizontalJetTest.lean) along convergent sequences in the input. The patch may depend on the ultrafilter, scale and precision threshold. At indices where the point orbit rank is smaller than the rank on the arithmetic component of the representative, one degree and one positive order suffice. The sum of the codimensions of the vanishing spaces through that order must exceed the order raised to the component's generic Lie dimension. The choices may vary with the index. The old linear mean bounds imply this test.
2. The [intrinsic height](../ZilberPink/HorizontalJetHeight.lean) of each arithmetic optimum is polynomially bounded in its chart cost, with exponent allowed to depend on the closed input.
3. The [boundary comparison](../ZilberPink/HorizontalJetBoundary.lean) holds for separated samples of arithmetic optima of growing cost whose limit lies outside the base. This condition is automatic if the input is compact in the classical topology.

Given the first condition, the last two together are equivalent to finiteness of the arithmetic optima. The interior proof uses neither small sections nor graph lifts. The normalized discrepancy need only be parametrized at values lying in the group. [HorizontalJetDirections](../ZilberPink/HorizontalJetDirections.lean) corrects sampled tangent vectors using the polynomial connection. Their base projections remain independent, and the derivative of the discrepancy kills them. [HorizontalJetSlice](../ZilberPink/HorizontalJetSlice.lean) and [HorizontalJetBounds](../ZilberPink/HorizontalJetBounds.lean) fix that many parameters along the fibers of the discrepancy. The [orbit rank estimate](../ZilberPink/HorizontalJetOrbit.lean) applies to the displaced frame uniformly in the group by transversality of the negative Hodge components. These ingredients bound the defect of the arithmetic component, including for sequences on varying subvarieties.

[HorizontalJetConclusion](../ZilberPink/HorizontalJetConclusion.lean) uses these comparisons on [ordinary powers](../ZilberPink/HorizontalJetPowers.lean) of chosen arithmetic realizations. The remaining comparison premise is limited to variations with the faithful spreads and dimension bounds specified in `CurveAndHigherJetTests`. The existence of realizations meeting the tests remains open. [Hodge and period geometry](../ZilberPink/AnalyticZilberPinkReduction.lean) holds on all smooth bases in the coordinate model.

### Transferring auxiliary measurements without group containment

For the interior comparison [AuxiliaryJetMeasurements](../ZilberPink/AuxiliaryJetMeasurements.lean) proves that the existing `HasMeasurements` hypothesis on one representative implies the linear mean bound and the order test. It makes no assumption that the discrepancy belongs to the group. Alternatively one can use a strict codimension inequality on auxiliary charts on the indices with a rank drop, with degree and order fixed across those indices.

The auxiliary hypothesis still requires the *normalized* solution to belong to the group. [AuxiliaryJetRecenter](../ZilberPink/AuxiliaryJetRecenter.lean) translates such a solution in its implicit coordinates and restores the initial value by right multiplication. Each [Taylor test](../ZilberPink/AuxiliaryJetEquations.lean) of a rational equation then vanishes as a rational function of the center. Its numerator belongs to the auxiliary chart prime and hence to the representative prime. [AuxiliaryJetGroup](../ZilberPink/AuxiliaryJetGroup.lean) deduces the group equations in the entire normalized germ at the representative. This argument works at each individual index for equations of arbitrary height. The [maximal rank comparison](../ZilberPink/AuxiliaryJetTransfer.lean) for the jet matrices still uses fixed degree and order and holds eventually. This proves the transfer without constructing the measured bands themselves.

The [measured-volume criterion](../ZilberPink/MeasuredPowerCriterion.lean) derives the [intrinsic height estimate](HEIGHT.md#height-bounds-from-measured-polynomial-lattices) from controlled growth of the measurement scale. Compact inputs need only the interior estimates. In general one also needs the stated affine and volume estimates near the boundary.

## Arithmetic point heights

### Arithmetic points and interior jet tests

Fix a smooth irreducible model stable over the algebraic numbers. The arithmetic subvariety selected for comparison may have positive dimension. An arithmetic point on it can have additional Hodge classes, so a basis at that point need not compute the generic group. The orbit rank of the point is bounded above by the generic orbit dimension. This inequality suffices for an interior defect comparison.

- `ProjectiveModel.StableOverAlgebraics.exists_separatedSheet_two` in `PointSheetDouble` gives one uniform power, for every sufficiently large budget k, every subvariety of chart cost at most k defined over the algebraic numbers, and **any** second budget l ≥ k. One point separates tests at both budgets with the respective bounds. In charts where the coordinates of that point have norm at most k, a neighborhood of radius exp(−kᶜ)/2 admits dyadic approximation satisfying every chart equation. The cost bound for the approximants is polynomial in k and linear in the number of bits. For the simultaneous separation, two implicit systems at a common avoiding tuple have equal chart primes and tangent dimensions. The projected coordinates can be chosen independently of the two scales.
- `ProjectiveModel.exists_arithmetic_displacement` in `PointSheetDisplaced` recovers genuine points on the original subvarieties near an interior limit. Starting from negligible displacements at the first exponent, the approximation can be made negligible at any prescribed higher fixed exponent. The resulting chart cost is polynomial in the first scale. This is an estimate at selected centers. It gives no strict saving in the exponent of the bit cost at the same resolution.
- `Variation.HasPointHeightWitnesses` in `PointSheetHeight` asks for each arithmetic point on an arithmetic optimum to lie on some subvariety of no greater orbit dimension. The logarithm of the intrinsic tensor height of that subvariety must be bounded by one subpower function of a common chart budget for the optimum and the point. The witness need not be arithmetic or stay inside the optimum. Both `Variation.OptimalHeightBound.pointHeightWitnesses` and `Variation.ArithmeticPointHeightBound.pointHeightWitnesses` suffice. One uses the optimum itself and the other uses the singleton.
- `Variation.ArithmeticPatch.HasDropJetTest.defect_le_of_nearby_witness` transfers the low flag equations using the same gap representative at two negligibly separated samples. The horizontal directions and order test are retained at the original sample. `ModelObj.finite_descent_of_point_witnesses` in `PointSheetFiniteness` proves arithmetic descent and finiteness for the closed input given the witnesses, interior drop tests and the existing sector escape test. For a classically compact input, `ModelObj.finite_descent_compact_of_point_heights` needs only interior drop tests and the arithmetic-point height bound.

`ModelObj.PointWitnessJetPowers.dropJetPowers` and `Coordinates.atypicalLocus_of_point_witness_jets` in `PointSheetPowers` carry this criterion to the general reduction. The realization, interior patch and jet estimates, height witnesses and tests at infinity remain assumptions. In this version the escape test still includes a generic volume bound on the projected component. Arithmetic-point heights are sufficient for the interior estimate. No polynomial estimate for heights of arbitrary algebraic points is proved for the realizing variations.
