# Filtered descent in §5

[Section 5.3 of the manuscript](../main.tex) uses a scalar test to descend configurations in a fiber. The Lean theorems in `ZilberPink.OrbitDescent` characterize exactly when the configurations admit algebraic coordinates. **Applying this criterion to generated Hodge flags still requires an arithmetic proof of the scalar test.**

## A common change of basis

Take a finite-dimensional complex space $U=\mathbb C^\iota$ and any family of subspaces $W_j\subseteq U^{\oplus\nu_j}$, each with finitely many copies. Let $K=\overline{\mathbb Q}\subset\mathbb C$. Write $A^{\oplus\nu_j}$ for the action of the same matrix $A$ on every copy. Lean proves the equivalence of the following statements.

1. The [alternating scalar tests](ZilberPink/OPSubspaces.lean) hold on the Plücker lines of the $W_j$.
2. For every $\sigma\in\operatorname{Aut}(\mathbb C/K)$ there is **one** $A_\sigma\in\mathrm{GL}(U)$ such that $A_\sigma^{\oplus\nu_j}W_j=\sigma W_j$ for every $j$.
3. There is **one** $A\in\mathrm{GL}(U)$ such that every $A^{\oplus\nu_j}W_j$ admits a basis with entries in $K$.

[`configurationRatios_plucker_iff_move`](ZilberPink/OPDiagram.lean) and [`configurationRatios_plucker_iff_algebraic`](ZilberPink/OPFrame.lean) take independent column presentations. [`pluckerRatios_iff_basis`](ZilberPink/OPSubspaces.lean) proves independence of the column bases. The common change of basis may have complex entries. The family may be infinite.

To include arrows $T_i\colon W_{s(i)}\to W_{t(i)}$, add their graphs to the family. [`pluckerRatios_diagram_iff`](ZilberPink/OPArrows.lean) gives simultaneous conjugacy respecting every arrow. [`exists_algebraic_diagram`](ZilberPink/OPDescent.lean) gives a common basis change in which every object has an algebraic basis and every arrow sends vectors with algebraic coordinates to vectors with algebraic coordinates.

## Which scalars are tested?

The [tensor criterion](ZilberPink/ODCriterion.lean) applies to a family of nonzero lines in sums of copies of tensor powers of $U$. For each finite subfamily take a tensor product of its generators and then any tensor power of that product. Call the resulting vector $x$. List its components in the various copies, permuted in every possible way on the tensor slots. For any two length-$l$ selections from the list, form their alternating tensors $v$ and $w$. [`AlgebraicRatios x`](ZilberPink/OWAlgebraic.lean) requires

$$
v\ne0,\qquad w=\lambda v \quad\Longrightarrow\quad \lambda\in K.
$$

Proportionality is tested on the **whole vectors**. [Their coordinates](ZilberPink/OWPolynomial.lean) are homogeneous determinant polynomials. [`alternate`](ZilberPink/OWAlternating.lean) realizes each test as a signed sum of slot permutations on a selected copy of a common tensor power. These maps commute with the ambient action.

## Why one matrix suffices

* [Replace one column of an independent list](ZilberPink/OWRatios.lean). Each expansion coefficient is such a proportionality scalar. Arithmetic conjugation therefore preserves all linear relations with their coefficients fixed.
* [Interpolate the permuted lists](ZilberPink/OWSchur.lean) and average over permutations. [Expanding powers of sums](ZilberPink/OWSymmetric.lean) puts the averaged operator in the span of tensor powers. This proves the needed consequence of Schur–Weyl duality directly.
* [Compare the orbit equations in all degrees](ZilberPink/ODOrbit.lean). Specialization with nonzero determinants gives an invertible transformation. [Noetherianity](ZilberPink/ODIncidence.lean) handles infinite families. [Equivariance](ZilberPink/OWNecessary.lean) gives the converse.
* [A finite subfamily determines the common stabilizer](ZilberPink/ODFrame.lean). Specialize its orbit to algebraic coordinates. The remaining lines in the same frame are then fixed projectively by every arithmetic automorphism. [Normalize a nonzero minor](ZilberPink/OPNormalized.lean) to recover an algebraic column basis.

## The two measurements in Lemma 5.4

At a special value $a$ of the scalar parameter, a top line dies in the filtered image. The [image weight jump](ZilberPink/FlagRank.lean) gives some $n\in\mathbb N$ such that the exact integer weight at $n-a$ is strictly larger. This includes the other steps of the filtration. The [size comparison](ZilberPink/ODSeparation.lean) is formulated after the common terms cancel. For weights $w_0,w_1$ it requires a fixed $c>0$ and, at every precision $\varepsilon>0$, two fractions $u,v$ satisfying

$$
c\le u,\qquad |u-v|\le\varepsilon,\qquad |uw_0-vw_1|\le\varepsilon.
$$

These inequalities imply $c|w_0-w_1|\le (1+|w_1|)\varepsilon$, hence equality. If they hold for every reflected parameter under the assumption that $a$ is transcendental, the jump rules that assumption out. [`WedgeComparison`](ZilberPink/ODWeights.lean) asks for this comparison at the two exact image flags for each proportional pair. It is [equivalent to algebraicity of the ratios](ZilberPink/ODReverse.lean). Its comparison clause is vacuous when the scalar is algebraic.

The manuscript uses [OpenAI, *Effective Zilber–Pink for mixed Shimura varieties*, arithmetic specialization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L8512-L8525). This theorem concerns sizes on specializing disks and explicitly allows a diagram to have none. The Lean proof does **not** construct the requisite presentations and disks, obtain a positive active fraction or justify substitution before taking the second residue at a rank drop. It uses no axiom for the preprint. Proving `WedgeComparison` for the actual generated flags is an open part of the project.

## Horizontal jets

[Inverse interpolation](ZilberPink/OJVandermonde.lean) in [§5.3](../main.tex) takes distinct nodes $a_i$, a holomorphic frame $B$ with $h$ independent columns at zero and a scale $u(s)/s\to1$. On $l$ copies it applies the inverse of $((a_i u(s))^j)_{i,j}$ to the direct sum of the column spaces of $B(a_i s)$. [`Jet.interpolation_basis` and `Jet.plucker_specialization`](ZilberPink/OJPlucker.lean) give basis columns and nonzero Plücker representatives converging to those of the [submodule of jets of all holomorphic sections](ZilberPink/OJModule.lean) modulo $z^l$. Its complex dimension is $lh$.

For rational nodes, [`Jet.rational_jet_line`](ZilberPink/OJLinearMap.lean) gives a fixed rational linear map acting on the tensor product of the input Plücker vectors and the powers of $u$. If $u$ is holomorphic, [`Jet.rational_specialization`](ZilberPink/OJSpecialization.lean) factors the output as $s^m v(s)C(s)$ with $v$ a holomorphic unit and $C(0)$ the nonzero jet representative. These results apply to a Hodge step given in flat coordinates. They do not construct the generated Hodge systems or prove that their highest steps specialize with the required type.

[Membership in the analytic germ](ZilberPink/OGSection.lean) is equivalent to membership of every truncated jet in the corresponding space on every line through zero with direction in $K^d$. The section representing the jet may vary with the order. Apply an analytic row annihilating the subspace and use the product rule at the center. [The identity theorem and density](ZilberPink/OGDirections.lean) allow the directional radii to vary as well.

For two [conjugate rational differential equations](ZilberPink/OURational.lean) with conjugate initial values, Lean identifies the derivatives of [rational expressions](ZilberPink/OUHorizontal.lean) in the given analytic solutions. [Transport into flat coordinates](ZilberPink/OGTransport.lean) uses the product rule, the equation $T'=TC$ and $T(0)=1$. Only coefficients at the center are conjugated. No continuity of field automorphisms is required.

[`Jet.germ_map_of_comparison`](ZilberPink/OGComparison.lean) requires the scalar test on all jet spaces jointly with the auxiliary diagram, full column rank at the center, and [the rational presentations and analytic solutions](ZilberPink/OUGerms.lean) on each algebraic line. It gives one invertible matrix that respects the auxiliary spaces and identifies each moving subspace with its counterpart as an analytic germ. When the list of steps is finite these identities hold on a common neighborhood.

## Rigidity from a paired diagram

[In §5 the suspension](../main.tex) detects the varying copy of the Betti square by pairing it with a fixed reference copy. [`SquareSpan.exists_coefficients`](ZilberPink/YRCoefficients.lean) constructs the reference data on the [actual Betti square](ZilberPink/ASBetti.lean). There are [finitely many simple loop-invariant blocks](ZilberPink/YRBlocks.lean), with loop-equivariant projections whose ranges span the space. Cyclicity of the identity vector makes every projected reference vector nonzero. An [integral list](ZilberPink/YRCommutant.lean) spans the loop commutant over $\mathbb C$.

[The parameter hypothesis](ZilberPink/YRParameter.lean) for each block specifies analytic flags in flat coordinates on a connected parameter space, invertible loop matrices carrying these flags to one another, and a [diagram](ZilberPink/YRDiagram.lean)
$$
E\xrightarrow{\pi} Z\xrightarrow{q}Z'\hookleftarrow T_1\longrightarrow L\oplus L_o .
$$
Put $J=\ker\pi$. The polynomial closure of the loop matrices in $\mathrm{GL}(E)$ must contain $1+u\pi$ for all linear $u\colon Z\to J$. At one parameter point a flag step $F$ must miss some vector of $J$, and every pair of a varying block vector with its projected reference vector must lift through $T_1$ to $F$. [`lifts_of_strict`](ZilberPink/YRDiagram.lean) gives a sufficient condition using filtered maps. At the upper vertex the identifications need only respect the composite $q\pi$.

[Analytic continuation](ZilberPink/YRAnalytic.lean) and [polynomial closure](ZilberPink/YRClosure.lean) imply that every shear conjugate of the upper operator $D$ preserves $F$. The [linear test](ZilberPink/YRShear.lean) needs only the shears fixing $x\in F$. For a linear form $\ell$ killing $\pi x$ and $v\in J\setminus F$, take $u(z)=\ell(z)v$. Then $Dx$ and $Dx+\ell(\pi Dx)v$ both belong to $F$. Thus $\ell(\pi Dx)=0$ and $\pi Dx$ is a scalar multiple of $\pi x$. The arrows transmit the same scalar to both components of the lifted pair. Its nonzero fixed component forces the scalar to be one.

[`paired_flag_rigidity`](ZilberPink/YRSquare.lean) gives identity on $L$. [`Coefficients.unique`](ZilberPink/YRCoefficients.lean) gives equality on $L$ of two complex identifications with the same target arrows, the same images of the upper flags locally, and agreeing on the reference vector and conjugated integral reference actions. **The geometric suspension with these properties is still required.** In particular Lean has yet to derive the meridian spaces, unipotent monodromy and Hodge-index bound from the cohomology of $xy=f(u)$.

## Unipotent periods in the parameter test

[`ShearFamily.hasShears_of_generators`](ZilberPink/YUGenerators.lean) reduces the polynomial closure condition to finitely many forward and inverse translations in the affine closure of the loop matrices. The proof uses addition of shear parameters and [polynomial density of the integer grid](ZilberPink/YUGrid.lean).

Two results isolate the representation theory in the monodromy argument.

* [`meridianSpan_simple`](ZilberPink/YUMeridian.lean) assumes the meridian normally generates the group, acts as an involution and has the property that every nonzero minus vector generates a submodule containing the minus space. If the representation is nonzero and has no invariants, every nonzero submodule contains the simple module generated by the minus space.
* [`hasShears_of_simple_kernel`](ZilberPink/YUKernel.lean) assumes $J$ is simple for an algebra spanned by the actions on $J$ of invertible elements of the affine closure whose inverses belong to the closure and which act trivially on $Z$. It suffices that the shear directions realized in the closure separate the vectors of $Z$. For surjective $\pi$ and no loop invariants, [`hasShears_of_liftsFixed`](ZilberPink/YUSplitting.lean) deduces separation from a splitting hypothesis. Whenever a lift is fixed by all those elements acting identically on $J$, some lift of the same quotient vector must be fixed by all loops. The manuscript uses reductivity here. The Lean reduction assumes this fixed-lift property.

Given a diagram and a flag at one point satisfying the lift and missing-vector conditions, [`Diagram.orbitBlock`](ZilberPink/YUOrbit.lean) moves the upper flag by the full family of shears. In an explicit example the parameters are [normalized logarithms](ZilberPink/YULogarithm.lean) of coordinates on $(\mathbb C^\times)^d$. Every integer period occurs along a loop. The step $F^0$ is the [graph](ZilberPink/YUMatrices.lean) $v_0=\sum_{i=1}^d t_i v_i$ at the lift $t$. Its frames are horizontal and [change by locally constant integral matrices with integral inverses](ZilberPink/YUPeriods.lean) on overlaps.

[`Coefficients.graphTest`](ZilberPink/YUPeriods.lean) supplies this parameter test for any Betti coefficient family. The quotient and reference in the example carry constant one-step flags. The example neither realizes the moving Hodge filtration of the square nor supplies identifications with its arithmetic conjugates.

## Recovery on the Betti side

For a [moving Lie system](ZilberPink/AYMonodromy.lean), freeze the second coordinate of its square at the reference point $z$. Right multiplication by the moving loop matrix gives the [reverse loop action](ZilberPink/YRFrozen.lean). Evaluation on the identity vector recovers the original matrix. [Negative right multiplication by $\operatorname{ad}(v)$](ZilberPink/YRFrozenLie.lean) is an injective bracket map with integral matrix. Its image is exactly the monodromy Lie algebra of the restricted square, also for any finite-index subgroup of its loops. The [loop and torus identities](ZilberPink/YRFrozenEquivariant.lean) show that the moving filtration is [exactly the induced filtration](ZilberPink/YRFrozenFiltration.lean) along every path. [`existsUnique_recovery`](ZilberPink/YRRecovery.lean) compares two such Betti systems under a complex identification of their restricted squares conjugating finite-index monodromy images. The induced Lie isomorphism respects all corresponding loops and transported flags matched by that identification.

[`unique_lie_comparison`](ZilberPink/YRLieComparison.lean) proves uniqueness for bracket isomorphisms intertwining common target actions of a finite-index subgroup of the moving loops. Separately, [complex flat flag identities continue along all paths](ZilberPink/YRVariation.lean). A [rational bracket automorphism](ZilberPink/YRMoving.lean) preserving a flag germ of the moving variation is the identity. A [complex bracket automorphism](ZilberPink/YRFlatIdeal.lean) preserving the germ is the identity modulo the Lie ideal of vectors whose adjoints preserve the germ. This gives full rigidity if the complex Lie algebra is simple and the domain dimension is nonzero.

## Descent through a finite cover of an open set

The [filtered descent theorem](ZilberPink/AANDescent.lean) treats the analytic part of [recovery of the Lie connection in §5.4](../main.tex#L3113-L3162). The source is the moving Lie system of an integral variation on a smooth irreducible model. The target has [complex path transport](ZilberPink/RTTransport.lean), a bracket preserved by transport and a filtration with the same indices, holomorphic in short flat markings. The target needs no rational structure or polarization. Suppose a path-connected finite covering of a Zariski open carries a flat isomorphism between the two pullbacks. It need only preserve the bracket in one fiber and the filtration on one germ, possibly at a different point. Then it is the pullback of a **unique** flat filtered Lie isomorphism on the whole base.

1. The [loop image of the cover](ZilberPink/AANCover.lean) has finite index on the original base. The inclusion of the open surjects on fundamental groups. The covering subgroup is the stabilizer of a sheet.
2. The [normal core of the loop image](ZilberPink/AANIndex.lean) still has finite index. Given an arbitrary loop, apply the isomorphism before or after transport. Both Lie comparisons intertwine the core with the same conjugated target action. [Uniqueness on the core](ZilberPink/YRLieComparison.lean) makes them equal. [Extension by paths](ZilberPink/AANFlat.lean) is therefore independent of the path. The covering need not be normal.
3. [Analytic steps](ZilberPink/AANFlags.lean) follow directly from the integral variation axioms for the source. In local frames the [agreement locus](ZilberPink/AANAnalytic.lean) on each plot is cut out by holomorphic equations. Openness of the covering map gives interior downstairs. The [identity theorem](ZilberPink/AANContinue.lean) propagates the agreement.

This begins with a Lie comparison on the cover. It does not construct that comparison from the conjugate suspension or prove regular singular Riemann–Hilbert or algebraicity of the descended comparison.

## Specializing isomorphisms

A nonempty [countable union of projections](ZilberPink/OCFamily.lean) of complex polynomial zero sets with principal open constraints has a point in $K^n$ if the union is stable under every automorphism over $K$. For each coordinate either the projection of some piece [contains an open disk](ZilberPink/OCFiber.lean) or the union has countable projection. In the latter case [every value is algebraic](ZilberPink/OCBasis.lean). Fix an algebraic value and repeat in the fiber.

[`System.invariant_iff_model`](ZilberPink/OBModel.lean) applies this argument to a family of [linear and bilinear operations](ZilberPink/OBSystem.lean) depending polynomially on finitely many parameters. Isomorphisms and their inverses must lie in a prescribed algebra of operators with countably many vector-space generators. The family and the allowed operators must admit the [conjugation actions](ZilberPink/OBConjugate.lean). Under these assumptions invariance of the isomorphism class is equivalent to the existence of an isomorphic member with algebraic parameters. The isomorphism itself may have complex coefficients.

**Global algebraic descent is open.** The remaining steps include constructing the geometric suspension and its presentations, obtaining the joint arithmetic jet comparison, obtaining the normalized suspension comparison on a cover, and identifying the monodromy Lie subconnection of the conjugate algebraic connection. Regular singular comparison, logarithmic extension, a parameter family containing the connection on the original base and compatibility with the Betti anchor remain to be proved.

## Horizontal comparisons and their fields of definition

### The character determines the moving Lie system

For an integral variation on a smooth irreducible model, take the weight-zero moving system given by a monodromy splitting. Two such systems on the same pointed base admit a complex isomorphism of Lie algebras commuting with all path transports exactly when their moving characters agree. The [isomorphism is unique](ZilberPink/ACRMoving.lean). It and its inverse have rational entries in the preferred fiber markings. It is locally constant in the two markings centered at each point. It carries each Hodge summand and each filtration step onto its counterpart. Equality of traces on the constant loop supplies equality of the moving ranks.

The character first gives a rational intertwiner. Its [conjugation on endomorphisms](ZilberPink/ACRAdjoint.lean) maps the monodromy Lie algebras onto one another. Using the faithful adjoint coordinates recovers a possibly different intertwiner [preserving the bracket](ZilberPink/ACRBracket.lean). Fullness of both moving Lie algebras gives compatibility with the splittings. The trace bound therefore gives [finitely many such filtered Lie systems](ZilberPink/ACRFinite.lean) in any family on this base with bounded moving rank. There are countably many types without a rank bound. This classification does not assert an isometry or an integral isomorphism.

For polynomial operator diagrams as in [§5.4](../main.tex), [a countable orbit of isomorphism classes](ZilberPink/ACRCountable.lean) suffices for an algebraic parameter. Specialize in the invariant union of the classes and undo the conjugation. The algebraic parameter is fixed. The [application to moving systems](ZilberPink/ACRModel.lean) requires an assignment to **every** arithmetic conjugate on the same base such that a filtered Lie isomorphism between assigned systems gives an allowed isomorphism between the corresponding operator diagrams. Finiteness of Betti characters alone does not furnish this assignment. Conjugating the coefficients of a connection need not carry an analytic fundamental solution or an integral Betti polarization to one for the conjugate.

### Algebraicity of comparison maps on a punctured sphere

Some of the analytic-to-algebraic comparison used in [§5.4](../main.tex) can be proved directly on $\mathbb C\setminus P$ with $P$ finite. Use the convention $Y'=A Y$. A [horizontal map](ZilberPink/ACXGauge.lean) from $A$ to $B$ satisfies $F'=BF-FA$. Suppose $A$ and $B$ each admit [meromorphic changes of frame](ZilberPink/ACXLogFrame.lean) with meromorphic inverses such that the transformed coefficients times the local coordinate are bounded at [each deleted point and infinity](ZilberPink/ACXEnds.lean). Then a single-valued square $F$ has entries $q_{ij}(z)/\prod_{p\in P}(z-p)^N$ for complex polynomials $q_{ij}$ and one integer $N\ge 0$. The change of frame can be different at every end. Rectangular maps are also allowed under the logarithmic bounds in the original frames. These bounds hold for [sums of constant residues divided by linear factors](ZilberPink/ACXResidues.lean).

[Grönwall’s inequality along a radius](ZilberPink/ACXRadial.lean) with a logarithmic parameter gives [power bounds](ZilberPink/ACXGrowth.lean). Meromorphic frame changes preserve these bounds. [Clear powers of the finitely many linear factors](ZilberPink/ACXClearing.lean) and [apply polynomial growth](ZilberPink/ACXRational.lean) to each linear coordinate. An [invertible horizontal map has a horizontal inverse](ZilberPink/ACXInverse.lean).

For a variation, a [line realization](ZilberPink/ACXFrame.lean) supplies local fundamental matrices in a common global frame, invertible at their centers, satisfying the connection equation and the Betti overlap identities there. For two moving systems with such presentations and the stated end bounds, equality of their moving characters gives [inverse regular horizontal maps](ZilberPink/ACXRealization.lean) identifying the transported Lie brackets and filtrations. This proves algebraicity **over the complex numbers** of the comparison. It does not construct the global frames, the end extensions, or realizations of the arithmetic conjugates.

### Algebraic comparisons on a principal open of affine space

Let $D(p)=\{x\in\mathbb C^d:p(x)\ne0\}$ for one polynomial $p$, and fix $a\in D(p)$. [ACYDirections](ZilberPink/ACYDirections.lean) proves that a holomorphic function $f$ on $D(p)$ is $q/p^N$ there if, for a nonmeagre set of directions $v$, some power of $p(a+zv)$ times $f(a+zv)$ is a polynomial germ in $z$ at zero. The power and degree can vary with the direction. A countable union argument gives a fixed power and degree on a nonmeagre set. The higher [Taylor terms](ZilberPink/ACYTaylor.lean) are polynomials in the direction, so they vanish for every direction. Connectedness gives the formula throughout $D(p)$.

[ACYLines](ZilberPink/ACYLines.lean) obtains the germ condition from power bounds at the deleted parameters and infinity. For a holomorphic matrix $F$ satisfying $dF=B F-F A$, [ACYHorizontal](ZilberPink/ACYHorizontal.lean) proves that the entries have a common denominator $p^N$ if each coefficient system on the tested lines admits logarithmic frames at those ends. [ACYLogarithmic](ZilberPink/ACYLogarithmic.lean) verifies the end conditions for finite sums of constant matrices times polynomial logarithmic differentials. These results give algebraicity over $\mathbb C$ for a supplied horizontal map. They leave open the construction of conjugate filtered systems and their comparison maps in [§5.4](../main.tex).

### Meromorphic disks, scalar graphs and arithmetic coefficients

On a quasi-projective model, [MeromorphicCurveAt](ZilberPink/ADCDisk.lean) asks that the punctured germ lie in one standard affine chart and that its coordinate ratios be meromorphic at the puncture. The [meromorphic disk test](ZilberPink/ADCGraph.lean) for a subset says that membership arbitrarily close to zero along any such holomorphic punctured unit disk implies membership throughout a smaller punctured disk. For a classically closed set given by one analytic equation on each plot germ, the test is **equivalent** to Zariski closedness. [Regular maps](ZilberPink/ADCRegular.lean) preserve meromorphic disks. In the proof of sufficiency, [monic equations](ZilberPink/ADCMeromorphic.lean) bound the coordinates of the [lifted disks](ZilberPink/ACPBranch.lean) above a line after a finite power substitution. The [criterion using all disks](ZilberPink/ACPClosed.lean) remains available. Holomorphic disks with essential singularities are unnecessary for the equivalence.

A scalar function with local holomorphic extensions in affine charts has a Zariski closed graph in the Segre product with the affine line if it is meromorphic along every tested disk. For a matrix, [ADCHorizontal](ZilberPink/ADCHorizontal.lean) verifies this last hypothesis if, after a possibly different power substitution on each tested disk, the pullback satisfies a horizontal equation whose two coefficient matrices admit meromorphic logarithmic frames. [ADCRational](ZilberPink/ADCRational.lean) gives ratios of complex polynomials on a common nonempty relative Zariski open of each irreducible subvariety in any chart meeting it. The proof [substitutes into the graph equations](ZilberPink/ADCEquations.lean), [specializes from a generic point](ZilberPink/ADCUltra.lean) and [computes the value from the sum of the roots](ZilberPink/ADCRatio.lean). The formula there does not assert regularity at an arbitrary prescribed point of the whole model.

On a stable model, [ADCCountable](ZilberPink/ADCCountable.lean) proves that any Zariski closed set with countably many conjugates under the complex field automorphisms fixing $\overline{\mathbb Q}$ has homogeneous equations over $\overline{\mathbb Q}$. For an arithmetic scalar graph, [ADCArithmetic](ZilberPink/ADCArithmetic.lean) chooses a denominator nonzero at a prescribed point. The ratio works on specializations of its affine coordinates over $\overline{\mathbb Q}$ wherever the denominator remains nonzero. Thus it gives the germ on any plot inside the arithmetic closure of the point. [ADCDescent](ZilberPink/ADCDescent.lean) obtains this conclusion for a matrix given countability of the **actual conjugate functions** for each entry in fixed frames. Countability of the isomorphism classes of Betti systems alone does not establish this hypothesis. Constructing filtered algebraic realizations with the needed arithmetic comparisons in [§5.4](../main.tex) remains a separate step.

### Arithmetic horizontal Lie isomorphisms on a punctured line

Let $P$ be a finite set of algebraic complex numbers. In a supplied [realization](ZilberPink/ACXFrame.lean) on $\mathbb C\setminus P$, the local comparison matrices satisfy the differential equation at their centers and a compatibility law with the Betti markings on overlaps. [LieDescentLocal](ZilberPink/LieDescentLocal.lean) propagates the differential equation to neighborhoods and proves that a horizontal endomorphism in these markings is locally flat. [LieDescentFlat](ZilberPink/LieDescentFlat.lean) proves that such endomorphisms commute with path transport. On the moving Lie system of a polarized integral variation, an invertible flat map preserving the bracket is the identity. Thus a horizontal Lie isomorphism **out of** a moving realization is [unique](ZilberPink/LieDescentUnique.lean).

Assume the connection matrices and brackets in the chosen frames transform equivariantly under all automorphisms of $\mathbb C$ fixing $\overline{\mathbb Q}$. Arithmetic coefficients of rational functions defining the matrices and bilinear brackets suffice. Differentiating [polynomial quotients](ZilberPink/LieDescentScalar.lean) shows that conjugation of a regular matrix takes the [horizontal equation](ZilberPink/LieDescentEquation.lean) to itself. No continuity of a field automorphism is used. [LieDescentComparison](ZilberPink/LieDescentComparison.lean) proves that any regular horizontal Lie isomorphism in these frames has algebraic numerator coefficients. When both connections admit logarithmic frames at the punctures and at infinity, regularity follows for the isomorphism and its inverse, with denominators that are powers of $\prod_{p\in P}(z-p)$.

For two such moving realizations on the same line, equality of the based loop characters [gives mutually inverse arithmetic horizontal isomorphisms carrying the brackets and every filtration step](ZilberPink/LieDescentExistence.lean). The filtrations need no arithmeticity hypothesis. This proves descent of the comparison in the specified arithmetic frames. Existence of those frames, their arithmetic connection and bracket laws, and realization of arithmetic conjugates in [§§4–5 of the manuscript](../main.tex) remain separate inputs.

## Local continuation of a moving comparison

### From arbitrarily small comparison germs to uniform moving sheets

The local analytic continuation problem has a solution for compatible affine linear systems. The criterion uses low coefficients and a surviving common denominator on the base. It places no lower bound on the radius of the original germ.

* `ZilberPink.MovingPicard.exists_affine_extension` extends a germ solving all directional equations to the full ball. The input bounds the directional coefficients for displacement vectors shorter than the radius. The proof solves the integral equation on each radial interval by inverting a small Volterra operator on continuous paths. Its endpoint depends analytically on the parameters. Agreement with the given germ and analytic uniqueness propagate all directional equations. The theorem does require an initial joint solution.
* `ZilberPink.Coordinates.ProjectiveModel.SampleWindow.AffineSystem.exists_inner_extension` verifies those smallness hypotheses on the half-radius ball using the automatic pole and coordinate-derivative bounds. `.exists_extension` packages the resulting solutions on any finer window.
* `ZilberPink.Coordinates.WeightEstimate.continues_frame` propagates agreement with the transported flags. The determinant must remain nonzero. One sufficient certificate is a polynomial in the graph coordinates whose product with the determinant equals a nonvanishing analytic scalar.
* `ZilberPink.Coordinates.Variation.WindowGerm.graph` and `.agrees_graph` build a bounded `WindowGraph` with the polynomial horizontal rows and transported flags. This uses two arbitrary strict increases of the sheet exponent. The hypotheses include the comparison equations, the base projection and filtered agreement **on the central germs**, a determinant certificate with a surviving low numerator on the base, and a central graph norm at most `exp(u^e)`. That bound includes the period coordinates. It does not follow from the Weil metric estimate alone. No height bound on the graph polynomial in the determinant certificate is needed.

The resulting graph can be used in `Variation.WindowGraph.displaced`. The order estimate on the comparison prime, the arithmetic presentation of the local comparison and the arithmetic height witnesses are separate inputs. No representation theorem for arbitrary variations follows from the local continuation result.

### Finite ramification at a puncture

In [`HodgeMinors.flag_of_power`](ZilberPink/HodgeRamifiedFlag.lean) the flag on a punctured disk is given by a single-valued frame. After pullback by $t\mapsto t^m$ with $m>0$, suppose the filtration is represented by a holomorphic matrix that is invertible off zero. It can lose rank at zero. Then the original filtration admits a holomorphic frame **invertible at zero**. The proof removes the common vanishing order of the maximal minors for each step and descends their projective coordinates. Selecting sections from the highest index down gives one basis for all steps. This is analytic descent through a power map. It gives no field of definition.

### Frames on the punctured line

The [frame theorem](FRAMES.md) gives a regular connection and a constant filtration over the complex numbers, without any arithmetic hypothesis on the punctures or supplied system of differential equations. On a line with algebraic punctures, [one global comparison with an independent conjugate](ZilberPink/GaugeBoundedDescent.lean) is necessary and sufficient for an arithmetic filtered Lie realization. [A finite local test](ZilberPink/DiskGaugeOne.lean) suffices under a rigidity hypothesis. Producing the comparison remains open.
