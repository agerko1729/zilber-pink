# Realization of the moving variation

[Realization on a closed fiber](#realization-on-a-closed-fiber) is proved for rational three-dimensional monodromy ideals. In general, it is equivalent to the universal one-match test at the end of this page.

An open [matching hypothesis for individual points](../ZilberPink/PointRealizationTest.lean) would extend the [rational singleton criterion](POINTS.md#how-the-rational-test-handles-complex-coefficients) to general complex bases.

For a fixed arithmetic punctured line and a pointed covering curve, see the [construction of the Galois action](COVERS.md#the-pointed-galois-action) and [the resulting trace, direct image and adjoint criteria](COVERS.md#which-arithmetic-traces-are-controlled). See [integral actions at all algebraic marks](COVERS.md#arithmetic-actions-in-the-original-integral-lattice) for the bound on the field degree. The conditions concerning more general bases and families are described below.

The [period guide](PERIOD.md) gives the smaller weight-zero tests with full monodromy Lie algebra and the compact theorem in terms of height, sections and mean jet order. The [general reduction](../ZilberPink/ABARealization.lean) separates representability on a cover from arithmetic finiteness on stable bases.

[§§4 and 7 of the manuscript](../../main.tex) require compatible Betti, arithmetic and filtered de Rham objects. Lean constructs the Betti square and extends its representation to an abstract fiber product under a finite character orbit and a comparison of geometric images. There is also a local criterion for reconstructing a variation. **Existence of the compatible triple is open in Lean.**

## Extension from the moving character

Let $V$ be a polarizable integral variation on a smooth irreducible base, $z$ a point and $D$ its [monodromy splitting](MOVING.md#algebraic-monodromy). Put $W=D.\mathrm{moving}$, the weight-zero variation on the Lie algebra of the algebraic monodromy group. Let $N$ be normal in $\Gamma$ and $\sigma$ a representation of $N$ in the coordinates of $W_z$. The comparison hypothesis is about the **image** of $\sigma$.

- Over $\mathbb Q$ its image must equal the integral loop matrices of $W$ viewed over $\mathbb Q$.
- Over $\mathbb Q_p$ this set of loop matrices must be contained in the image, which must be contained in its topological closure. The overgroup is a topological group and $\sigma$ is continuous.

The [character criterion](../ZilberPink/AZCriterion.lean) says that the character $a\mapsto\mathrm{tr}(\sigma(a))$ has finite orbit under conjugation by $\Gamma$ exactly when there is a finite-index subgroup $H$ containing $N$ on which $\sigma$ has a unique bracket-preserving extension, with image in the Zariski closure of $\sigma(N)$ in $\mathrm{GL}(W_z)$. Membership means that every polynomial in the matrix entries vanishing on $\sigma(N)$ also vanishes on each extended matrix. The extension preserves a finitely generated full lattice, possibly different from the lattice of $W_z$. In the $p$-adic case $H$ is open and the matrix action is continuous.

[If the trace is invariant](../ZilberPink/AMTheorem.lean), the extension with a lattice exists on the whole overgroup. Containment of its image in the geometric closure can still require passage to a finite-index subgroup. Uniqueness fixes the restriction to $N$ in the given coordinates and ranges over all bracket-preserving extensions on the chosen subgroup, including discontinuous ones.

For the relation with arithmetic representations see [Litt, Proposition 3.1.1](https://arxiv.org/pdf/1809.03524#page=9). The Lean proof works with abstract groups and the specific adjoint of the variation. It does not invoke the étale fundamental group.

1. The [trace pairing](../ZilberPink/MLCoefficients.lean) separates elements of the span of the loop matrices. Invariance of trace makes conjugation on the labels a multiplicative linear action on this span. Every linear relation survives conjugation by testing against the other matrices.
2. [Differentiated polynomial equations](../ZilberPink/ATExponential.lean) describe the complex Lie algebra. In the reverse direction iterate the invariant differential operator on polynomials vanishing on the group and use the exponential curve. [Change of field and density](../ZilberPink/ATMonodromy.lean) preserve the description by saturated integral columns.
3. [The structure constants](../ZilberPink/AMConstants.lean) are integral. The [adjoint embedding](../ZilberPink/AMChange.lean) identifies the moving space with the tangent space of its own matrix closure over any characteristic-zero field. Restriction gives exactly the prescribed action on $N$. [Uniqueness](../ZilberPink/AMUnique.lean) follows because conjugation is determined on the span, which contains the adjoint image. The [lattice](../ZilberPink/ATFrameLattice.lean) comes from the integral span of the geometric matrices.
4. [Semisimplicity and nondegeneracy of the Killing form](../ZilberPink/AYMonodromy.lean) persist over every characteristic-zero field. [The action](../ZilberPink/AYExtension.lean) preserves this form and a finite-index normal subgroup fixes all Lie ideals over that field.
5. To obtain containment in the geometric closure, [differentiate the bracket equations](../ZilberPink/AZTangent.lean). The Killing form shows that [every derivation is inner](../ZilberPink/AZDerivation.lean). Thus the complex Lie algebra of the bracket automorphism group [lies in the moving monodromy Lie algebra](../ZilberPink/AZBracketGroup.lean). Exponential coordinates and finiteness of the number of connected components give a [finite bound on cosets](../ZilberPink/AZCosets.lean). A tuple violating this bound over another characteristic-zero field would give finitely many separating polynomials. [Specializing their coefficients and the matrices together](../ZilberPink/AZFieldBound.lean) preserves the nonzero tests and all vanishing tests on integral loops. The [resulting subgroup](../ZilberPink/AZAdjoint.lean) contains $N$ and has finite index. This last step needs only inclusion of the loop matrices in $\sigma(N)$.

[A separate criterion](../ZilberPink/ATRealization.lean) uses the character of the original variation. Its action on the moving Lie algebra [matches the integral matrices of the moving loops](../ZilberPink/ATLoop.lean). [Finite character orbit descends to a subrepresentation](../ZilberPink/AOMatrixOrbit.lean) of a semisimple matrix representation. The [curve comparison](../ZilberPink/AOCurve.lean) spells out the surjectivity, trace equivariance and semisimplicity required for that descent.

### A curve detecting monodromy in §4

For a smooth irreducible projective coordinate model, [`exists_surjective_curve`](../ZilberPink/AAGSurjectiveCurve.lean) supplies a smooth irreducible curve mapping regularly to the base. Unless the base is a single point, the map may be a locally closed embedding. In the one-point case it can be constant. At every point of the curve the induced map on topological fundamental groups [is surjective and preserves the whole monodromy group](../ZilberPink/AAGCurveTransport.lean). One can [prescribe any finite set of additional punctures](../ZilberPink/AAGPuncturedCurve.lean).

The manuscript uses the Lefschetz hyperplane statement recalled by [Esnault and Kerz, Remark 1.2](https://arxiv.org/pdf/2408.13910v5#page=3), where they cite Goresky and MacPherson. The Lean proof [restricts a finite covering](../ZilberPink/AAGRestriction.lean) from [Noether normalization](../ZilberPink/AAANormalization.lean) to an [affine line supplying all loop classes](../ZilberPink/AAGLine.lean). [`CurveProjection`](../ZilberPink/AAGCurveDefs.lean) records a polynomial map onto a punctured affine line, relative affine equations, a monic equation for each coordinate, and a finite topological covering with holomorphic inverse germs. The [coordinate ring formed on the curve points](../ZilberPink/AAGCurveRing.lean) is a finite module over the ring generated by the parameter and the inverses of its differences with the deleted values. [Continuous lifts of plots are holomorphic](../ZilberPink/AAGCurveProjection.lean).

### The pointed curve over algebraic numbers

For a model stable under the field automorphisms of ℂ fixing the algebraic numbers, [`StableOverAlgebraics.exists_pointed_curve`](../ZilberPink/AALNumberField.lean) adds arithmetic conclusions to the curve theorem for smooth irreducible bases. Zero and one are deleted from the parameter line. [Any prescribed finite collection of algebraic values](../ZilberPink/AALPuncturedCurve.lean) may be deleted. All punctures are algebraic, the projected parameter is a polynomial over the algebraic numbers, and the curve-to-base map commutes with the arithmetic actions. [Algebraicity on the curve is equivalent to algebraicity of the parameter](../ZilberPink/AALCurveProjection.lean).

The proof [normalizes an affine coordinate ring over the algebraic numbers](../ZilberPink/AALNormalization.lean). A nonzero polynomial relation between the normalization coordinates over ℂ would yield a nonzero relation over the algebraic numbers. A [nonzero polynomial over the algebraic numbers](../ZilberPink/AALSimpleTest.lean) vanishes at every exceptional value. Choosing an [algebraic direction and line](../ZilberPink/AALLine.lean) yields the [arithmetic curve](../ZilberPink/AALArithmeticCurve.lean). A linear retraction on polynomial coefficients and density of algebraic points give [monic coordinate equations](../ZilberPink/AALMonic.lean) over the algebraic numbers.

[`SurjectiveCurve.FieldData`](../ZilberPink/AALNumberField.lean) records a single finite extension of ℚ in ℂ containing $i$, the punctures, the marked curve and image coordinates, and the coefficients of the parameter, the curve equations, the monic relations and the [homogeneous graph equations](../ZilberPink/AALGraph.lean). The graph equations are relative to the given models. The common field accounts for the point and equations used in [§4](../../main.tex). Scheme-theoretic étaleness, the comparison of fundamental groups and the finite Galois orbit assertion are separate from this construction.

### Direct image and the trace orbit

[`exists_arithmetic_line`](../ZilberPink/AAIArithmetic.lean) chooses the curve and its degree $q>0$ independently of the variation. The topological [line restriction](../ZilberPink/AAILine.lean) also exists over ℂ without arithmetic stability. For any rank-$r$ integral variation the [direct image](../ZilberPink/AAIVariation.lean) of its restriction to the curve has rank $qr$ and the same weight. Markings enumerate the actual covering fibers. Each change of marking permutes the sheets and changes integral coordinates within them. The pairing, Hodge spaces and holomorphic horizontal frames are direct sums. On pullback, the [marked-sheet inclusion](../ZilberPink/AAITransport.lean) intertwines path transports even when the endpoint labels differ.

Let $C,F,X$ denote the profinite completions of the topological fundamental groups of the curve, line and base at matched points. The map $C\to X$ is [surjective](../ZilberPink/AAICompletion.lean) by compactness and density. The [dyadic representation](../ZilberPink/AAIPi.lean) of each variation has the closure of the integral loop image as its image. On $C$ the original is a [subrepresentation](../ZilberPink/AAICompletedSheet.lean) of the direct image. The trace pairing of the latter on $C$ is nondegenerate because it is the representation of a variation on the smooth curve.

For specified automorphisms of all three groups, assume both maps commute with the automorphisms when tested by the respective traces. [Finiteness of the line trace orbit then implies finiteness on the base](../ZilberPink/AAIOrbit.lean). In particular, the moving system admits the [extension above](../ZilberPink/AAIOvergroup.lean) over $\mathbb Q_2$ if the normal subgroup maps continuously and isomorphically onto $X$, conjugation satisfies the indicated trace compatibilities and the line trace orbit is finite. The [pointed-system equivalence](TRACE.md#what-the-rectangle-premise-says-for-a-fixed-group) identifies the exact strength of the fixed-group comparison on the line.

**Open in §4.** Construct and compare the geometric étale system, obtain finite Galois orbit and realize the passage to a finite-index subgroup by the appropriate changes of field and cover. To interpret the closure above as the manuscript's connected inner group $J$, one needs the identification of that closure with $J$ on the chosen cover. Extension over an integral model and punctual purity of the moving sheaf also remain open. The group-theoretic results alone cannot supply the arithmetic returns needed in §2.

## The identity on the square

[Existence of the Betti square](../ZilberPink/ASBetti.lean) holds for the moving variation on any smooth base in the model. The target of §4.3 is a weight-zero triple with a cyclic vector as in [EZP, Definition 6.5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1696-L1705). The proof here constructs the Betti system directly from the two-sided span of the loops.

- Embed the span of the loop matrices of $W$ in the lower left block of the endomorphisms of the two pullbacks of $W$. Equality of the generic and monodromy Lie algebras [puts the generic group in algebraic monodromy](../ZilberPink/ASGeneric.lean). Left and inverse right multiplication therefore preserve the span. [Intersect with the reference lattice](../ZilberPink/ASSquare.lean) to get a polarized integral variation on $X\times X$.
- At $(z,z)$ the [identity vector](../ZilberPink/ASSeed.lean) is integral and [of type $(0,0)$](../ZilberPink/ASHodge.lean). Moving the second argument alone generates the span. [Diagonal loops fix the vector](../ZilberPink/ASDiagonal.lean). An intertwiner acts both by left and by right multiplication by its value at the identity. Hence the commutant is commutative and the simple constituents [occur without repetition](../ZilberPink/ASSimple.lean).
- [The bracket](../ZilberPink/ASRecover.lean) gives an injective integral matrix intertwining every diagonal loop. It intertwines the [Hodge tori transported along every path](../ZilberPink/ASCarry.lean), giving a local rational Hodge subobject in the diagonal pullback. On a base model stable over the algebraic numbers, [finiteness on the arithmetic powers of this square](../ZilberPink/ASCriterion.lean) suffices for finiteness of optima on the original variation.

### The square over the coefficient field

The [two orbit criteria for the square](../ZilberPink/AVSCriterion.lean) use the same moving image hypotheses as above. They construct the square and its group action together. There is no separate comparison hypothesis for the square.

Write $K$ for the coefficient field, $\rho$ for the extension to $H$ and $L_K$ for the $K$-span of $\sigma(N)$. The [fiber product](../ZilberPink/AVSAction.lean) is $H\times_{H/N}H$. Each pair $(g,h)$ acts on $L_K$ by
$$
T\ \longmapsto\ \rho(h)\,T\,\rho(g^{-1}).
$$
The [comparison isomorphism](../ZilberPink/AVSEquiv.lean) uses the same integral retraction as the Betti square. It works over any characteristic-zero field when the span of $\sigma(N)$ agrees with the span of the integral loop matrices. If in addition the geometric image contains the loop matrices and the extension lies in its polynomial closure, [the square action in these coordinates](../ZilberPink/AVSRealization.lean) has the following properties.

- On $N\times N$ it [agrees with each square loop](../ZilberPink/AVSTransport.lean) whose two factor matrices correspond. [Both coordinate axes](../ZilberPink/AVSLoop.lean) realize every pair of loop matrices. Exact image comparison over $\mathbb Q$ and dense comparison over $\mathbb Q_p$ [pass to the square](../ZilberPink/AVSComparison.lean). The $p$-adic action is continuous.
- The [geometric action](../ZilberPink/AVSInvariant.lean) is semisimple with distinct simple constituents and a cyclic integral identity vector. The full action is in its [polynomial closure](../ZilberPink/AVSPolynomial.lean), so it preserves each geometric invariant subspace. Every diagonal pair fixes the identity and respects the [same integral bracket embedding](../ZilberPink/AVSDiagonal.lean) as on the Betti side.
- Pairs with equal image in $H/N$ permute the matrices of $\sigma(N)$. Their [integral span](../ZilberPink/AVSLattice.lean) gives a full invariant lattice over $\mathbb Z$ or $\mathbb Z_p$ containing the identity. The [trace-orthogonal projector](../ZilberPink/AVSProjector.lean) onto $L_K$ is [defined over $\mathbb Q$](../ZilberPink/AVSProjectMap.lean) and [commutes with both group actions](../ZilberPink/AVSProjectAction.lean), including the generic group actions over $\mathbb C$.

After [extension to an algebraically closed coefficient field](../ZilberPink/AVSScalarExtension.lean), each [eigenvalue of $(g,h)$ on the square](../ZilberPink/AVSPurity.lean) has the form $\beta/\alpha$, with $\alpha$ an eigenvalue of $\rho(g)$ and $\beta$ one of $\rho(h)$. The proof does not require diagonalizability. If all eigenvalues of both matrices are algebraic and have absolute value one under every complex embedding, [the same holds for the square](../ZilberPink/AVSWeightZero.lean). This transfers a given weight-zero condition for individual pairs. It does not construct Frobenius elements or prove the hypothesis for them.

The construction permits any complex reference point. It leaves the comparison with arithmetic fundamental groups and sections at algebraic points open. A compatible vector in the filtered de Rham realization, filtered descent in §5 and the arithmetic estimates on powers also remain open.

## Circle twists and horizontal flags

The alternative route in §7.3 extends a grading from one fiber. The manuscript also cites [Esnault–Kerz, Theorem 1.1](https://arxiv.org/pdf/2408.13910v5#page=2) for the extension step. There are two separate implications here.

1. Suppose the untwisted transport restricts irreducibly to a normal subgroup and the reference rotations intertwine a continuous circle of real flat twists on that subgroup. If the twists preserve the determinants of all transports and the twist at $1$ is the original system, [the rotations extend uniquely to real flat identifications](../ZilberPink/RTGraded.lean). On the full group the discrepancy is scalar by irreducibility. Its determinant is one, so continuity makes it constant in the circle parameter.
2. Start with an integral lattice atlas, pointwise polarized splittings and overlap compatibility. On a chart at every point suppose the rotation $U_\zeta$ satisfies
   $$
   dU_\zeta(v)=\big((1-\zeta)\theta(v)+(1-\zeta^{-1})\eta(v)\big)U_\zeta
   $$
   with $\theta$ complex linear in $v$. [The circle law](../ZilberPink/RHConnection.lean) forces the lowering and raising identities. [Extracting a differentiable frame](../ZilberPink/RHRotation.lean) only uses differentiability of the rotations. The filtration-lowering part of its logarithmic derivative gives a [holomorphic horizontal frame](../ZilberPink/RHFrame.lean), using [Cauchy integration in several variables](../ZilberPink/RHAnalytic.lean). [Assembly](../ZilberPink/RHLattice.lean) gives a variation on the given atlas.

The first conclusion does **not** supply the second hypothesis. Construction of the harmonic metric and its twists, compatibility giving a pointwise circle action and polarization, and the differential equation in the charts still have to be proved. The family and finite-cover hypotheses of §7 and the path-geometric presentation also remain open.

### Spreading a pointed complex base

[The pointed spread](../ZilberPink/PointedSpread.lean) realizes every smooth irreducible coordinate model $A$ with marked point $z$ as an entire fiber of a regular map $p:S\to T$. Both models are smooth and stable under automorphisms of $\mathbb C$ fixing $\overline{\mathbb Q}$. The parameter $b$ of this fiber is generic over that field. The map and a regular section through $z$ commute with those automorphisms. At every point, in local holomorphic coordinates, $p$ forgets the last $\dim A$ coordinates. The injective fiber map is a closed embedding in the Zariski topology. A regular map to the original ambient projective space recovers the source coordinates, so regularity of a map into $A$ can be tested after the embedding.

The [parameter](../ZilberPink/SpreadData.lean) records closed equations, the deleted boundary and finitely many [collision tests](../ZilberPink/SpreadPairs.lean) on pairs with the same projected coordinates. The [lower dimension bound](../ZilberPink/ArithmeticSpreadDimension.lean) comes from descent of the exceptional set for a regular projection. A [generic fiber test](../ZilberPink/GenericFibers.lean) uses the Baire theorem and [automorphisms of tuples](../ZilberPink/TupleOrbits.lean) with identical algebraic relations. It lets the collision tests control pairs in adjacent fibers. This gives the [upper bound](../ZilberPink/SpreadTotal.lean) and holomorphic sections in [combined coordinates](../ZilberPink/SpreadProduct.lean). Shrinking by invariant opens retains the whole marked fiber and the section.

The construction concerns the pointed variety in §7. It leaves open the relative compactification with normal crossings, the auxiliary family of curves and extension of the variation. It supplies no measurement estimates.

### Based loops in a pointed arithmetic spread

For each smooth irreducible coordinate model and any marked point,
[SpreadExact](../ZilberPink/SpreadExact.lean) constructs a pointed
arithmetic spread with split surjection on the classical fundamental
groups from total space to parameter space. Its kernel is exactly
the image of the marked fiber's fundamental group. In particular
that image is normal. The theorem does not assert that the map from
the fiber group is injective or that an arbitrary representation
of that group descends through its image.

On a dense open of the total space, fixed projection coordinates
split into parameter and fiber coordinates. Removing the image
of the projective graph boundary gives a finite covering over
a principal affine open by
[CoordinateCover](../ZilberPink/CoordinateCover.lean).
[RelativePuncturesExact](../ZilberPink/RelativePuncturesExact.lean)
gives vertical loop representatives on the hypersurface complement
over a smaller parameter open. The marked fiber meets both opens
by arithmetic minimality of the total variety.
Lift the vertical representatives through the covering, use local
injectivity in the parameter chart to keep the parameter fixed,
and push them forward through the dense open inclusion.
[SpreadRestriction](../ZilberPink/SpreadRestriction.lean)
uses the section to correct a projected loop that contracts only
in the larger parameter space. The argument applies to
nonprojective bases.

Audit endpoints include
`ZilberPink.Coordinates.ModelObj.exists_coordinate_cover`,
`ZilberPink.PathCover.exists_relative_exact` and
`ZilberPink.Coordinates.ModelObj.exists_exact_pointedSpread`.

### Injectivity after refining the total space

[PathCover.exists_relative_injective](../ZilberPink/PunctureTowerInjective.lean) starts with a hypersurface complement in the product of two affine spaces, given by an equation over the algebraic numbers. It gives a possibly smaller nonempty principal open in the **total affine space**, defined over the algebraic numbers, on which inclusion of each fiber induces an injection on fundamental groups at every base point. This is a statement about the refined fibers. It does not establish injection for the original complement or the fibers of an arbitrary extension of the family.

The `PunctureTower` modules prove this by induction on the number of fiber coordinates.

* `Slide`, `Sites`, `Square` and `Roots` construct a continuous retraction along a square of moving finite configurations. Disjoint disk displacements carry punctures and the distinguished section. The section is treated as an additional site, and its preimage is controlled separately.
* `Loops`, `Fiber`, `Diagram` and `Base` use this retraction on a nullhomotopy to prove that vertical injections detect loop classes. Reducing a loop to its vertical class then propagates injectivity from a parameter subset to the corresponding monic family.
* `Pullback` and `Injective` cut away the bad lines at each stage, using resultants over the whole preceding coordinate block. Shearing back produces a single arithmetic equation. [PunctureTowerSimultaneous](../ZilberPink/PunctureTowerSimultaneous.lean) further restricts the parameter space. Its `exists_relative_split` gives middle exactness, fiber injection and a continuous section with constant algebraic fiber coordinates simultaneously over every smaller classically open parameter subset.

[FaithfulPiece](../ZilberPink/FaithfulPiece.lean) gives a smooth nonempty Zariski open in any base such that, for each point of the open, there is a [pointed arithmetic spread of that open](../ZilberPink/FaithfulSpread.lean) with an injective fiber map and a split exact classical fundamental-group sequence. The open is fixed before choosing the point. The spread may depend on the point.

[DenseOptima](../ZilberPink/DenseOptima.lean) explains why shrinking is useful. To prove finiteness of the optima in all closed inputs, it suffices to prove finiteness in the whole base of a smooth dense piece of each smooth regular pullback. One can also use a surjective regular cover with finite fibers of that piece, if finiteness is proved on **all closed inputs** on the cover.

[DenseRealization](../ZilberPink/DenseRealization.lean) gives an equivalence for finiteness of all optima. Test only the whole base of each smooth regular pullback admitting a faithful spread at every point. The [resulting implication for the atypical locus](../ZilberPink/AtypicalLocusSpread.lean) requires a moving loop realization with comparison estimates on its powers for these bases when the rank and monodromy dimension are at least four and the domain dimension at least two. It also requires the higher-dimensional period geometry. A split exact sequence alone does not produce the requisite comparison system.

### Completion and extension of the moving representation

[SplitCompletion](../ZilberPink/SplitCompletion.lean) proves
that profinite completion preserves a split short exact
sequence with finitely generated kernel. Every homomorphism
from that kernel to a finite group is detected by a finite
permutation representation of the total group on translates
of homomorphisms. This gives injection after completion.
The fiber groups above are finitely generated.

[SpreadCompletion](../ZilberPink/SpreadCompletion.lean)
identifies the conjugation action on the fiber group through
its inclusion. Finiteness of the ordinary rational trace
orbit is equivalent to finiteness of the completed dyadic
trace orbit. [SpreadExtension](../ZilberPink/SpreadExtension.lean)
applies the bracket extension theorem to the moving system.
Finiteness of its orbit is equivalent to existence of a
rational extension on a finite-index subgroup of the total
group containing the fiber group. It is also equivalent to
existence of a continuous dyadic extension after passing
to an open finite-index subgroup of the completed total group
containing the completed fiber group. Both versions include
uniqueness among bracket-preserving extensions on the chosen subgroup, a full invariant lattice
and membership in the polynomial closure of the geometric
matrices. Finiteness of the original character orbit suffices
for both. These are classical groups and their completions.
The existence of a sufficiently small subgroup with invariant
trace, the étale comparisons and the production of horizontal
Hodge flags do not follow from the split exact sequence.

Audit endpoints include
`ZilberPink.Coordinates.FaithfulSpread.completed_exact`,
`ZilberPink.Coordinates.FaithfulSpread.rational_iff_dyadic_extension`
and
`ZilberPink.Coordinates.FaithfulSpread.extensions_of_finite_orbit`.

### A linear criterion and a separate Hodge condition

On a fixed faithful spread, [SpreadBetti](../ZilberPink/SpreadBetti.lean)
gives two equivalent tests for finite orbit of the moving
character. One asks for an integral representation of the
entire classical total group with an integral injection of
the moving representation along the fiber. The other allows
both the total representation and the injection to be complex.
The implication from either inclusion to finite orbit works
for any fiber variation. It uses an elementary fact in
[RestrictedCharacters](../ZilberPink/RestrictedCharacters.lean).
For a fixed family of matrices the trace on an invariant
subspace of fixed dimension has finitely many possibilities
at each matrix, since all eigenvalues come from the original
matrix. The traces extend linearly to the span, so testing
finitely many matrices suffices. Every conjugate of the
fiber representation embeds in the same restriction.

[SpreadIsometry](../ZilberPink/SpreadIsometry.lean) proves that
the extension from finite orbit preserves the fiber
polarization. [IntegralRepresentation](../ZilberPink/IntegralRepresentation.lean)
takes an integer basis of the full invariant lattice.
It gives one rational change of basis for the entire
subgroup action. [InducedLattice](../ZilberPink/InducedLattice.lean)
clears the denominators of the comparison by one nonzero
integer. The injected lattice may have finite index in the
lattice of the distinguished summand.

For a prescribed integral representation, weight, labels
and rational polarization at the reference point,
[DeckPeriod](../ZilberPink/DeckPeriod.lean) proves an
equivalence between existence of a variation with those data
and existence of equivariant polarized horizontal flags on
the based path cover. The forward construction uses reverse
parallel transport. [DeckVariation](../ZilberPink/DeckVariation.lean)
descends the flags through local sections and identifies
the resulting loop matrices exactly.

For the rational moving extension on a finite-index subgroup,
the additional condition `MovingLift.HasFlags` asks for
polarized horizontal flags of weight zero on the path cover
equivariant for this subgroup. It imposes no agreement with
the moving filtration on the marked fiber.
[InducedDeck](../ZilberPink/InducedDeck.lean) sums translates
of these flags over cosets with the same change of lattice.
[SpreadInduction](../ZilberPink/SpreadInduction.lean) constructs
a variation on the stable total model, of rank equal to
the subgroup index times the moving rank. The identity coset
gives a Betti inclusion along the marked fiber. The
[moving Lie comparison](../ZilberPink/MRMoving.lean) uses this
inclusion to recover a local Hodge representation. The
other cosets can carry different monodromies. Arithmetic
finiteness is required for the entire induced system.
The construction needs no algebraic model of a covering
space for the finite-index subgroup.

[DenseInduction](../ZilberPink/DenseInduction.lean) specifies
the integer matrices on every total loop. Any weight-zero
variation with exactly those loop matrices yields the same
local comparison. Testing arithmetic finiteness only for
that matrix representation on one spread of each faithful
pullback suffices for finiteness of all optima.
[AtypicalLocusInduction](../ZilberPink/AtypicalLocusInduction.lean)
restricts the extension and ordinary power comparison
premises to faithful bases of rank and monodromy
dimension at least four and domain dimension at least
two. The higher period geometry lemma used there is [proved here](../ZilberPink/AnalyticZilberPinkReduction.lean).

The linear criterion supplies neither the horizontal flags
nor the arithmetic estimates. In particular, the equivalence
in `SpreadBetti` concerns representations only.

Audit endpoints include
`ZilberPink.Coordinates.FaithfulSpread.finite_iff_integral_inclusion`,
`ZilberPink.Coordinates.FaithfulSpread.finite_iff_complex_inclusion`,
`ZilberPink.Coordinates.Variation.exists_deckFiltration_iff`,
`ZilberPink.Coordinates.FaithfulSpread.MovingLift.exists_comparison`,
`ZilberPink.Coordinates.Variation.finiteOptima_of_faithful_induction`
and
`ZilberPink.Coordinates.atypicalLocus_of_induced_comparisons`.

### Unconditional instances of the extension

For a stable smooth irreducible model, every marked point,
including a transcendental one, has a
[faithful spread with a regular retraction](../ZilberPink/SpreadRetraction.lean).
[SpreadRange](../ZilberPink/SpreadRange.lean) keeps the whole
spread inside the projective image of the model by imposing
its invariant closure and removing its invariant boundary.
The same spread works for every variation. The character
orbit is finite, and [StableLift](../ZilberPink/StableLift.lean)
proves `HasFlags` for every moving extension provided by
the orbit criterion. Pullback by the retraction gives the
flags. Its geometric monodromy image ensures bracket
compatibility, so uniqueness identifies the subgroup action.

More generally, [SpreadGraphMap](../ZilberPink/SpreadGraphMap.lean)
starts with an arbitrary regular map to a stable model.
On a smooth dense open of the source, the map extends
regularly to a faithful arithmetic spread of that open.
The model of the open uses graph coordinates. Every
variation pulled back from the target extends to the same
spread and has finite trace orbit there.

A [continuous lift of a plot](../ZilberPink/InjectivePlotLift.lean)
through a locally injective regular map is holomorphic.
Consequently a regular covering of classical point spaces
with a finite fiber has the analytic sheets needed for
direct image. For a stable target,
[CoverSpread](../ZilberPink/CoverSpread.lean) proves finite
trace orbit on a faithful spread of a dense open for
**every** variation on the covering source. The direct
image variation on the target gives the desired Betti
inclusion and the moving Lie comparison on the entire
source. Arithmetic finiteness on powers of that direct
image remains a separate hypothesis.

Audit endpoints include
`ZilberPink.Coordinates.ModelObj.exists_stable_horizontal_spread`,
`ZilberPink.Coordinates.ModelObj.exists_spread_pullbacks`,
`ZilberPink.Coordinates.ModelObj.exists_cover_spread`
and
`ZilberPink.Coordinates.DirectImage.Charts.finiteOptima`.

### Horizontal extensions on covers of stable targets

[HorizontalCoverGraph](../ZilberPink/HorizontalCoverGraph.lean)
gives the entire smooth source a second model in the
coordinates of an ambient graph. Projection to the old
coordinates recovers a local injective projection of the
required dimension.
[HorizontalCoverSpread](../ZilberPink/HorizontalCoverSpread.lean)
extends **any** regular map to a stable target throughout
a pointed arithmetic spread of its source. The sequence of
classical fundamental groups is split and exact in the
middle. If the original map is injective on fundamental
groups the spread is faithful. There is no restriction to
a dense piece in these statements.

Suppose in addition the original regular map is a
covering on classical points with a finite fiber. Its
source and the map itself can have arbitrary complex
coefficients. [HorizontalCoverPath](../ZilberPink/HorizontalCoverPath.lean)
identifies the two based path covers by a homeomorphism.
Compose the map of path covers from the spread with
the inverse of this homeomorphism. The result
[retracts onto the path cover of the marked fiber](../ZilberPink/HorizontalCoverGroup.lean)
and is equivariant for the subgroup of loops lifting
to loops on the selected sheet. This subgroup contains
the fiber group and has finite index.

[HorizontalCoverRetraction](../ZilberPink/HorizontalCoverRetraction.lean)
uses injective plot lifting to show that this retraction
takes lifted holomorphic plots to holomorphic plots.
It supplies actual polarized horizontal flags, with
exact agreement on the path cover of the entire marked
fiber. The same choice of spread and subgroup works for
all variations on the source. Their trace orbits are
finite. For each moving system,
[HorizontalCoverMoving](../ZilberPink/HorizontalCoverMoving.lean)
identifies the action with the unique bracket-preserving
extension. Here the lattice change is the identity.
The existence of an appropriate covering for a general
source and the arithmetic estimates for the resulting
systems remain open.

Audit endpoints include
`ZilberPink.Coordinates.ModelObj.exists_exact_spread_map`,
`ZilberPink.Coordinates.ModelObj.spreadsMap_of_injective`,
`ZilberPink.Coordinates.FaithfulSpread.DeckRetraction.on_fiber`
and
`ZilberPink.Coordinates.ModelObj.exists_cover_horizontal_spread`.

### The integral character criterion on a given spread

[SplitCharactersSamples](../ZilberPink/SplitCharactersSamples.lean)
uses nondegeneracy of the trace pairing to transfer
linear relations between translates with the same
character. A finite orbit gives one finite sample of
group elements interpolating all the translates.
[SplitCharactersAction](../ZilberPink/SplitCharactersAction.lean)
forms the integral span of translated vector valued
matrix coefficients. Evaluation on the sample embeds
[this lattice](../ZilberPink/SplitCharactersLattice.lean)
in a finite free abelian group. Evaluation at the
identity is an integral left inverse to the inclusion
of the original lattice. In
[finite coordinates](../ZilberPink/SplitCharactersMatrix.lean)
the inclusion intertwines the kernel action.
Equivariance of the left inverse is not asserted.

For every variation in the given fiber,
[SplitCharactersSpread](../ZilberPink/SplitCharactersSpread.lean)
shows that a finite trace orbit, an integral inclusion
with an integral left inverse, an integral inclusion
and a complex inclusion are equivalent. The ambient
representation in each case is of the **whole**
classical fundamental group of the total space.
No horizontal filtration is obtained from this
equivalence.

[HorizontalCoverMap](../ZilberPink/HorizontalCoverMap.lean)
keeps an arbitrary map to a stable target on a new
faithful spread using just one existing faithful spread.
Consequently, when such a spread exists, finding a
spread with finite trace orbit is equivalent to finding
any regular map to a stable model with a complex
representation whose pullback contains the given
representation. See
[HorizontalCoverBetti](../ZilberPink/HorizontalCoverBetti.lean)
and the general equivalence in
[SplitCharactersSpread](../ZilberPink/SplitCharactersSpread.lean).
A retraction on a finite-index overgroup of the loop
image suffices for all variations at once. Another
[sufficient criterion](../ZilberPink/HorizontalCoverInclusion.lean)
is a finite-index image and trivial action of the
kernel on the given representation.

Audit endpoints include
`ZilberPink.Trace.SplitExact.exists_primitive_inclusion`,
`ZilberPink.Coordinates.FaithfulSpread.finite_iff_primitive`,
`ZilberPink.Coordinates.Variation.finite_spread_iff_stableBetti`
and
`ZilberPink.Coordinates.ModelObj.exists_virtual_spread`.

### Hodge realization along a dominant regular map

Let $f\colon A\to B$ be a regular map of smooth irreducible
complex models with Zariski-dense image. Fix any source point
$z$, a polarized integral variation $V$ on $A$, and a
moving adjoint $E$ at $z$.
[MultisectionHodge](../ZilberPink/MultisectionHodge.lean)
proves the equivalence of the following conditions.

* The monodromy of $V$ sends the kernel of
  $f_*\colon\pi_1(A,z)\to\pi_1(B,f(z))$ to a finite set.
* The moving representation embeds in the pullback of
  a complex representation of the target group.
* It embeds in the pullback of the monodromy representation
  of a **polarized integral weight-zero variation on all of**
  $B$.

The inclusion is complex linear. The loop comparison
then gives a local Hodge representation of the moving
system. The argument does not assert that the original
variation itself descends to $B$.

[MultisectionMinimal](../ZilberPink/MultisectionMinimal.lean)
selects a minimal dominant closed subset and a smooth
open piece lying in one affine chart. No proper closed
condition there can still dominate. If adjoining an
affine coordinate to the map had dense image in
$B\times\mathbb A^1$, the image would contain a
nonempty open set. Slicing at a fixed coordinate
would contradict minimality. Hence over a dense open
only finitely many values of each coordinate occur in
each fiber. See
[MultisectionFinite](../ZilberPink/MultisectionFinite.lean).
The common projection of the graph gives a
[finite covering](../ZilberPink/MultisectionCover.lean)
over a possibly smaller open. This proves
[existence of multisections](../ZilberPink/MultisectionDominant.lean)
and [finite index of the image on loops](../ZilberPink/MultisectionIndex.lean).

[MultisectionKernel](../ZilberPink/MultisectionKernel.lean)
shows that a normal subgroup has finite image precisely
when the moving adjoint kills it. For a system killing
the kernel,
[MultisectionInduction](../ZilberPink/MultisectionInduction.lean)
and [MultisectionGeometry](../ZilberPink/MultisectionGeometry.lean)
first produce a variation on the open by induction
from the multisection.
[MultisectionProjection](../ZilberPink/MultisectionProjection.lean)
raises loop matrices to a common power that kills the
permutation of sheets. The complex span of these
powers is a [rational Hodge subspace](../ZilberPink/MultisectionSpan.lean)
of endomorphisms. The conjugation action on this
space kills the kernel of the map from open to ambient
loops. The associated integral subsystem therefore
[extends across the entire algebraic boundary](../ZilberPink/MultisectionExtension.lean).
Projection onto the distinguished diagonal block
[covers the monodromy Lie algebra](../ZilberPink/MultisectionAdjoint.lean).
Semisimplicity gives an
[intertwining inclusion](../ZilberPink/MultisectionInclusion.lean).
The [comparison](../ZilberPink/MultisectionRealization.lean)
and the [bracket identification](../ZilberPink/MultisectionMarking.lean)
work at any marked source point.

[MultisectionIdeal](../ZilberPink/MultisectionIdeal.lean)
shows that the Lie algebra of the closure of the monodromy
of any normal subgroup is perfect. A
[virtually solvable kernel](../ZilberPink/MultisectionSolvable.lean)
therefore has finite image for every variation.
When the target is stable over the algebraic numbers,
[MultisectionArithmetic](../ZilberPink/MultisectionArithmetic.lean)
gives the arithmetic realization with the identity
source cover. No arithmeticity of the map, the source,
or the open used for induction is required. Finiteness
of optima still requires arithmetic estimates on
the comparing systems. The existence of an appropriate
dominant map for arbitrary variations is open.

Audit endpoints in `ZilberPink.Coordinates` include
`ProjectiveModel.RegularInCharts.exists_multisection`,
`ProjectiveModel.RegularInCharts.finiteIndex_of_denseRange`,
`Variation.MonodromySplit.finiteKernel_iff_betti`,
`Variation.MonodromySplit.finiteKernel_iff_hodge`,
`Variation.MonodromySplit.exists_dominant_comparison`,
`Variation.finiteKernelImage_of_solvable`,
`Variation.FiniteKernelImage.exists_realization`
and `ModelObj.exists_dominant_spread`.

## Hodge realization on a product of targets

For a normal subgroup $K$ of the fundamental group of a smooth
irreducible model $A$, write $I(K)$ for the Lie algebra of the
complex algebraic closure of its monodromy image. By
[JointDominanceIdeal](../ZilberPink/JointDominanceIdeal.lean)
it gives a polarized integral subsystem of the endomorphism
variation in a reference marking. In
[JointDominanceLie](../ZilberPink/JointDominanceLie.lean)
its vanishing is equivalent to finite image and
$$
I(K\cap J)=I(K)\cap I(J)
$$
for normal subgroups $K,J$. Indeed, mixed group commutators
lie in the intersection. [Algebraic closure and differentiation](../ZilberPink/JointDominanceCommutator.lean)
show that the right side modulo the left side is abelian.
The polarized complement realizes this quotient as an
abelian ideal of the semisimple monodromy Lie algebra.

Now take two regular maps out of $A$. The
[kernel for their paired map](../ZilberPink/JointDominanceLoops.lean)
is the intersection of their loop kernels. If the original
variation has finite image there, the first kernel centralizes
the second kernel’s Lie ideal, and the second acts through
a finite group on the complementary ideal. See
[JointDominanceOrbits](../ZilberPink/JointDominanceOrbits.lean).
[The bracket](../ZilberPink/JointDominanceBracket.lean)
embeds each ideal subsystem in its own moving adjoint.
[Their sum](../ZilberPink/JointDominanceSum.lean)
contains the original moving representation.

A regular map has `HasHodgeLifts` if **every** polarized
integral variation on the source with finite monodromy image
on the kernel admits a comparison of its moving representation
with the pullback of a polarized integral weight-zero variation
on the entire target. The comparison is a complex linear
equivariant injection. [Pairing](../ZilberPink/JointDominancePair.lean)
preserves this property. Thus the exact Betti and Hodge
criteria of [JointDominance](../ZilberPink/JointDominance.lean)
apply to any finite product of individually dominant regular
maps, even when the combined map fails to dominate and its
loop image has infinite index. All regular maps to
[products of curves](../ZilberPink/JointDominanceCurves.lean)
have Hodge lifts, including maps with constant projections.
The same holds for targets mapping to such products with
[virtually solvable loop kernel](../ZilberPink/JointDominanceTargets.lean),
including coverings. The individual curves here need not
be arithmetic.

A stable target with these properties yields a moving loop
realization when the original monodromy is finite on the
kernel. [JointDominancePullback](../ZilberPink/JointDominancePullback.lean)
identifies the moving representations after a finite source
cover. [JointDominanceCover](../ZilberPink/JointDominanceCover.lean)
proves the same criterion for linear comparisons of loop
matrices there. Finiteness on the kernel of the map from
the cover is necessary for **every** moving loop realization.

[JointDominanceDetection](../ZilberPink/JointDominanceDetection.lean)
allows a different stable dominant target for each nonzero
monodromy Lie direction $X$. Require just $X\notin I(\ker f_*)$
for that target. This condition is equivalent to a finite
joint kernel image for a tuple using at most the monodromy
Lie dimension many such factors. With
[simple complex monodromy Lie algebra](../ZilberPink/JointDominanceSimple.lean),
finite image on a pair of kernels’ intersection requires
finite image on at least one kernel.

### A single residual system

Among **all** maps to stable targets with `HasHodgeLifts`,
[minimize the dimension](../ZilberPink/JointDominanceMinimal.lean)
of $I(\ker f_*)$. The point target is available and pairing
shows that the minimum gives a least ideal. Its underlying
matrix space is unique at the chosen reference point.
[JointDominanceAction](../ZilberPink/JointDominanceAction.lean)
proves that the induced infinitesimal action of this ideal
on itself accounts for both the monodromy and generic
Hodge Lie algebras of the subsystem. Its rank equals
its monodromy Lie dimension. For every stable dominant
target, and more generally for every stable target map
with Hodge lifts, the kernel already contributes the
entire monodromy Lie algebra of this subsystem.

[JointDominanceResidual](../ZilberPink/JointDominanceResidual.lean)
proves that existence of a moving loop realization for the
original variation is **equivalent** to existence for this
one weight-zero subsystem. [Restriction](../ZilberPink/JointDominanceRestriction.lean)
works on the same cover. In the other direction the complement
has a comparison on the minimizing stable target. [Combining
the comparisons](../ZilberPink/JointDominanceCombine.lean)
uses the cover of the residual realization and a product of
stable targets. Rank zero requires no new realization.

[JointDominanceConclusion](../ZilberPink/JointDominanceConclusion.lean)
retains the numerical and spread restrictions on the
**original** variation. It removes the cases covered by the
kernel criterion after a finite source cover. In the rest,
only a single residual system of positive rank and period
dimension needs a realization. Its rank can be smaller than
the lower bound on the original rank. This reduction does
not construct the remaining realizations, even for arbitrary
complex curves. Arithmetic comparisons on powers and the
higher-dimensional boundary geometry remain separate inputs.

Audit endpoints in `ZilberPink.Coordinates` include
`Variation.subgroupLie_inf`,
`ModelObj.FactorwiseDominant.hodgeLifts`,
`ModelObj.hasHodgeLifts_of_curve`,
`ModelObj.HasHodgeLifts.of_solvable_kernel`,
`ProjectiveModel.RegularInCharts.HasHodgeLifts.finiteKernel_iff_hodge`,
`Variation.MovingLoopRealization.finiteKernelImage`,
`Variation.detectedByTargets_iff_tuple`,
`Variation.exists_residualMonodromy`,
`Variation.ResidualMonodromy.unseen`,
`Variation.ResidualMonodromy.realization_iff`,
`remainingRealizations_iff_ideals` and
`atypicalLocus_of_residual_ideals`.

## A marked line over an arithmetic parameter space

Fix a pointed line restriction and a faithful spread of its target, based
at the image of the marked point on the curve.
[`ProjectiveModel.LineRestriction.exists_transport`](../ZilberPink/RelativeLineTransport.lean)
constructs the second faithful spread and the family of marked punctured
planes in the two squares on fundamental groups. The map to the original
total group has finite index. The number of punctures is exactly that
of the given line, and no variation is needed to make these choices.

The construction [extends regular maps](../ZilberPink/RelativeLineSpread.lean)
equivariantly by spreading their graphs. The arithmetic closure of the
specified fiber is the whole total space. Including the ordered punctures
and the plane coordinate in the [target](../ZilberPink/RelativeLineConfiguration.lean)
keeps them distinct. Arithmetic density makes the punctures descend to
the new parameters. The [map of parameters](../ZilberPink/RelativeLineDiagram.lean)
is dominant because its image contains the original parameter, which is generic over the algebraic numbers. [The two maps](../ZilberPink/RelativeLineBase.lean)
[respect sections and projections](../ZilberPink/RelativeLineFiber.lean).
Injectivity on the curve group follows from its covering of the original
plane and injectivity of the vertical group of the [tube](../ZilberPink/RelativeLineTube.lean).
Covering and surjectivity onto the original base group are used only on
the specified fiber.

[`RelativeLine.Diagram.exists_variation`](../ZilberPink/RelativeLineCharacter.lean)
recovers the actual direct-image loop matrices in the plane at the marked
parameter. Its period rank is unchanged. The propagated integral label
has a semisimple realization there, with positive energy if the direct
image has positive period rank. This result by itself supplies neither
horizontal filtrations at other parameters nor finiteness of the orbit
of the label.

### From the induced trace to the original spread

[Positive period dimension](../ZilberPink/PropagationPositive.lean) on the base forces positive period dimension for the induced line variation. The [total group diagram](../ZilberPink/PropagationTransport.lean) intertwines conjugation on fiber loops. The [marked summand](../ZilberPink/PropagationMatrices.lean) and the nondegenerate rational trace pairing transfer a finite orbit to the original fiber group. The curve surjects on that group. The [finite index argument](../ZilberPink/PropagationFinite.lean) recovers the orbit under the entire original total group.

[Local propagation data](PARAMETERS.md#propagation-at-a-generic-complex-parameter) for the moving character therefore give an [integral Betti inclusion](../ZilberPink/PropagationSpread.lean). An [additional extension step](../ZilberPink/PropagationComparison.lean) would have to supply horizontal flags for some lift. Its subgroup and integral marking may change. A [positive line](../ZilberPink/PropagationResidual.lean) always exists in the residual test. Existence of one satisfying **both** the propagation and flag requirements is the open input `PositiveLineInputs` in the [conditional theorem](../ZilberPink/PropagationHypotheses.lean).

## Changing the spread and descending a finite trace orbit

[`FaithfulSpread.finiteTraceOrbit_iff_finiteIndex`](../ZilberPink/RelativeLineDominance.lean)
concerns a regular map between smooth irreducible models and any integral
polarized variation on its target. If the image of the classical fundamental
group has finite index, the trace orbit is finite exactly when the orbit
of the pulled-back character is finite. The faithful spreads on the two
models are chosen independently. Dominant regular maps satisfy the index
condition. In particular the finiteness statement is independent of the
[spread](../ZilberPink/RelativeLineOrbit.lean) and the
[point](../ZilberPink/RelativeLinePoint.lean). It holds after any regular
pullback if it holds before pullback.

Spreading the graph of the two fiber inclusions, with one precomposed
by the given map, gives a [common comparison](../ZilberPink/RelativeLineComparison.lean).
Dominance on the parameters and the index on fiber groups imply
[finite index on total groups](../ZilberPink/RelativeLineIndex.lean).
Restriction of a character to a subgroup of finite index can lose
information. [`finite_extended_characters`](../ZilberPink/RelativeLineInduction.lean)
uses semisimplicity on restriction. Representations with the same
restricted character embed in one induced representation, which has
only finitely many possible subcharacters of the given dimension.

[`FaithfulSpread.primitive_iff_dominant_betti`](../ZilberPink/RelativeLineBetti.lean)
gives an equivalent test on **any** smooth irreducible model mapping
dominantly to the base. A complex Betti inclusion over a stable target
after that pullback is equivalent to an integral inclusion with an
integral left inverse on the original spread. For this test, faithful
spreads are needed only on the original base. One can restrict the
dominating model to a dense open admitting such spreads. In particular
a stable dominating source suffices for a finite orbit. These comparisons
refer to loop representations and impose no filtration on their extensions.

## A normalized punctured line

An [`AffineLine.ArithmeticChart`](../ZilberPink/RelativeLineNormalization.lean)
is an invertible affine change of complex coordinate taking every
deleted value to an algebraic number. This condition holds for arbitrary
sets of at most two deleted values, and whenever all normalized ratios
with respect to two distinct reference points are algebraic.
[`FaithfulSpread.finite_of_arithmeticCurve`](../ZilberPink/RelativeLineBetti.lean)
gives a finite trace orbit for every variation on every faithful spread
if a curve surjecting on the base group has such a normalized projection.
The curve need not dominate the base. The normalization hypothesis is
an additional condition on the punctures of the chosen curve.

On the curve, [`ArithmeticChart.exists_horizontal`](../ZilberPink/RelativeLineHorizontal.lean)
supplies a spread with horizontal lifts of all moving systems. The
normalized line itself can serve as the stable target of a moving
realization. This also gives a realization on the original model when
the curve projection extends there, or when a finite covering of the
model has such a normalized projection. For period rank one the
arithmetic power estimates on the normalized target suffice for
finiteness even without an extension of the projection. Finiteness
of the trace orbit alone leaves the general horizontal extension
problem open.

## Matching fibers on arithmetic bases

### Comparing independently chosen fibers

`WeightedVariation.OrbitMatch` means that adjoining the source fiber to the target fiber in the direct sum on the product leaves the target orbit dimension unchanged. The points are independently marked. For two fixed systems of equal weight, `matches_dichotomy` gives either a nonempty Zariski open of matched source points or containment in a countable union of proper subvarieties. By `nonmeagre_matches_iff_correspondence`, classical nonmeagreness is equivalent to matches along regular maps from a smooth irreducible model, dominant over the source. The proof enlarges a matched pair to a special subvariety preserving rank equality, uses countability to obtain dominance, and passes to a smooth piece. No regular choice of a target point on the original base is assumed.

`WeightedVariation.openOrbitBound_of_matches` transfers optimal finiteness of the target to a generic orbit bound on the source under this nonmeagreness assumption. The orbit increment remains zero on **all** subvarieties of the selected correspondence. For countably many fixed targets, `finiteOptima_of_countable_matches` transfers optimal finiteness if every source point has a match. This latter condition survives arbitrary restrictions. Nonmeagreness on the original base alone need not supply data on exceptional subvarieties.

For a fixed smooth base and rank, `finite_fullMatchSets` gives finiteness of the sets of source points matched to full weight-zero targets. Equal loop characters on that base identify the moving adjoints and preserve joint orbit ranks. Thus one can vary the full system, rank and base point by point over countably many possible bases. `nonmeagre_arithmeticFullMatches_iff` applies this to all stable bases by the countable parametrization up to isomorphism.

For a source with full monodromy Lie algebra, `nonmeagre_moving_matches` removes fixed factors of any one weight-zero target. Dominant pullback preserves the full source condition. At a generic point of the joint system on a matching correspondence, the kernel on monodromy Lie of the projection onto the target preserves the filtration. Its rationality forces it to centralize the generic group, and it meets the derived Lie algebra trivially. Projection to the source surjects on monodromy Lie. The two maps on moving adjoints give a local Hodge representation from the pullback of the target moving part to the moving part of the source pullback.

Consequently `complexAffineMatches_iff_varying` equates the fixed-target and varying-full-target open tests. `arithmeticFullMatches_of_loopRealization` gives a full target matching every point in the presence of a moving loop realization, and `ComplexAffineRealizations.varying` gives the implication between the corresponding global hypotheses. The [converse on a dense open](#realization-on-a-closed-fiber) uses a finite classical covering. Fullness of the target matters when the system can vary arbitrarily with the point. Constant systems reproducing the source fiber would otherwise suffice. Neither general matching nor the rational arithmetic estimate is proved.

The elliptic reduction has no general realization hypothesis. `Legendre.Factors.pointEllipticFinite_iff_line` equates ordinary power finiteness for the Legendre family with optimal finiteness for all weight-one systems admitting pointwise rank-two quotient maps that detect the parabolic on the point Lie algebra. The number and the quotient maps may vary by point. `pointEllipticFinite_of_rational` uses the rational whole test to deduce this conclusion.

### An obstruction to dominating the original base

Let $A,B$ be smooth irreducible models. Suppose $B^2$ carries a variation for which every irreducible closed subvariety strictly containing the diagonal has period dimension larger than the diagonal’s orbit dimension. Then there are [at most countably many dominant regular maps](../ZilberPink/DominantGraphSpecial.lean) $A\to B$. Each graph is special for a moving weight-zero variation on $A\times B$. As the system varies, [countability](../ZilberPink/CountableMovingSpecial.lean) follows from finiteness of loop characters in each rank and the comparison for moving systems.

If both bases are stable over $\overline{\mathbb Q}$, conjugation preserves dominance and regularity. Countability then gives [arithmetic equations for each graph](../ZilberPink/DominantArithmetic.lean). The Legendre system supplies the [diagonal estimate](../ZilberPink/DominantLegendre.lean) for the line minus $0,1$. The image of any such map to this line contains every transcendental parameter. Indeed it contains a nonempty open and its finite complement is invariant under field automorphisms fixing $\overline{\mathbb Q}$.

Consequently, for transcendental $t$ [no smooth irreducible stable model of any dimension dominates](../ZilberPink/DominantNoCover.lean) the line minus $0,1,t$ by a regular map. This rules out an argument requiring an arithmetic source mapping dominantly to every complex open. It does **not** rule out matching its variation on another base, or extending the variation across a puncture.

### A single match on a punctured line

The realization question reduces to [`OneArithmeticMatch`](../ZilberPink/MatchingOneTest.lean). The source is the complement in the complex affine line of the zeros of a nonzero polynomial. Only polynomials that fail the algebraic coefficient test need consideration. The source system has weight zero, full monodromy Lie algebra, rank at least four equal to the monodromy Lie dimension everywhere, period dimension one and generic orbit dimension greater than one. Ask for **one** source point and **one** point of a full weight-zero system on **some** smooth stable model, such that adjoining the source fiber in the direct sum leaves the target orbit dimension unchanged. The target may have any rank and dimension. The matching point may have smaller orbit dimension than the generic source.

The proof has two steps.

1. Meagreness of the source points with full arithmetic matches puts them in countably many proper algebraic subvarieties. Indeed the stable models are countable up to isomorphism and, for each fixed target model and rank, only finitely many match sets occur. In a nonempty classical open of an affine principal open, parallel punctured lines surject on the fundamental group. Pick a maximal point avoiding the countably many exceptional subvarieties in this open. The line through it inherits the generic domain dimension, full monodromy Lie algebra and monodromy dimension. Positive period persists because finite monodromy is equivalent to vanishing period. Matching is meagre on the line since it is not contained in any exceptional subvariety.
2. In dimension one, failure of nonmeagre matching leaves at most countably many matched source points. Choose a translation outside the differences of their coordinates. On the common principal open take the direct sum of the two pullbacks and pass to its moving adjoint. Projection onto each full factor gives a comparison with that factor's moving adjoint. Consequently every matched point for the new system would match both original points, whose coordinates differ by the chosen translation. The new system still satisfies all the rank, dimension and period tests. No independence or product assumption on the two monodromy groups is required.

Hence [`complexAffineMatches_iff_one`](../ZilberPink/MatchingOneConclusion.lean) holds. This is an implication between **universal tests**. It does not infer nonmeagre matching from one point for a single given variation. The proof may change the base and increase the rank. Only the realization hypothesis has been reduced to dimension one. The separate `RationalPointTest` still ranges over rational affine opens of arbitrary dimension. Both inputs remain open in general. Shrinking the base is allowed in the realization theorem below.

## Realization on a closed fiber

Fix a variation $V$ on any smooth complex base $B$. Use a monodromy splitting and write $M$ for its moving adjoint. [`ClosedFiberRealization`](../ZilberPink/FamilyComparison/ClosedFiber.lean) gives the following data.

1. A dense smooth open of $B$ and a regular surjection from a smooth base $C$ onto it. On complex points the map is a covering with finite fibers.
2. A pointed spread identifying $C$ with a closed fiber of a smooth total space $S$ stable over $\overline{\mathbb Q}$. The parameter is generic over $\overline{\mathbb Q}$ in the parameter space and may be transcendental. The image of the fiber fundamental group equals the kernel of projection to the parameter fundamental group.
3. A polarized integral variation $U$ of weight zero on $S$. On $C$ there is a rational Hodge injection from the pullback of $M$ into the restriction of $U$. A [rational Hodge retraction](../ZilberPink/FamilyComparison/HodgeInjection.lean) makes it a direct summand.

[**Unconditional case**](../ZilberPink/TernaryComparison/Realization.lean). If the simple complex ideals of the connected monodromy Lie algebra are [individually defined over $\mathbb Q$ and three-dimensional](TERNARY.md#hypotheses), these data exist for every such splitting. Geometric transport in any supplied faithful spread also gives a finite orbit of the original Betti character. Direct image of the moving adjoint on a dense open preserves the ideal condition, even when monodromy permutes the ideals.

[**General criterion**](../ZilberPink/FamilyComparison/ArithmeticMatches.lean). For this $V$, existence of the data is equivalent to nonmeagreness, in the classical topology, of the points of $M$ matched to full systems on arithmetic bases. For a weight-zero source with full monodromy Lie algebra, one can test the source itself. Universally quantified over all variations, existence is equivalent to the one-match test above.

A dominating correspondence supplies [maps on based loop matrices](../ZilberPink/FamilyComparison/LoopInclusion.lean). Duality for the trace pairing and faithfulness of the moving bracket give the injection with the required Hodge grading in every transported frame. The polarization supplies the retraction. A fixed integer clears the injection on this fiber, with no uniform estimate as the system varies.

**Limits.** The result does not specify the spread in advance or give an integral splitting, the original Hodge Lie projector, or compatible filtered de Rham and étale data. Compare the stronger conditional construction in [manuscript Proposition 7.1](../../main.tex) and its use of [Esnault–Kerz, Theorem 1.1](https://arxiv.org/pdf/2408.13910v5#page=2). See the [scope review](../SCOPE.md#the-manuscript-section-by-section) for the missing comparisons.
