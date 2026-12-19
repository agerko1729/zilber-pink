# Realization of the moving variation

[§§4 and 7 of the manuscript](../main.tex) require compatible Betti, arithmetic and filtered de Rham objects. Lean constructs the Betti square and extends its representation to an abstract fiber product under a finite character orbit and a comparison of geometric images. There is also a local criterion for reconstructing a variation. **Existence of the compatible triple is open in Lean.**

## Extension from the moving character

Let $V$ be a polarizable integral variation on a smooth irreducible base, $z$ a point and $D$ its [monodromy splitting](MOVING.md#algebraic-monodromy). Put $W=D.\mathrm{moving}$, the weight-zero variation on the Lie algebra of the algebraic monodromy group. Let $N$ be normal in $\Gamma$ and $\sigma$ a representation of $N$ in the coordinates of $W_z$. The comparison hypothesis is about the **image** of $\sigma$.

- Over $\mathbb Q$ its image must equal the integral loop matrices of $W$ viewed over $\mathbb Q$.
- Over $\mathbb Q_p$ this set of loop matrices must be contained in the image, which must be contained in its topological closure. The overgroup is a topological group and $\sigma$ is continuous.

The [character criterion](ZilberPink/AZCriterion.lean) says that the character $a\mapsto\mathrm{tr}(\sigma(a))$ has finite orbit under conjugation by $\Gamma$ exactly when there is a finite-index subgroup $H$ containing $N$ on which $\sigma$ has a unique bracket-preserving extension, with image in the Zariski closure of $\sigma(N)$ in $\mathrm{GL}(W_z)$. Membership means that every polynomial in the matrix entries vanishing on $\sigma(N)$ also vanishes on each extended matrix. The extension preserves a finitely generated full lattice, possibly different from the lattice of $W_z$. In the $p$-adic case $H$ is open and the matrix action is continuous.

[If the trace is invariant](ZilberPink/AMTheorem.lean), the extension with a lattice exists on the whole overgroup. Containment of its image in the geometric closure can still require passage to a finite-index subgroup. Uniqueness fixes the restriction to $N$ in the given coordinates and ranges over all bracket-preserving extensions on the chosen subgroup, including discontinuous ones.

For the relation with arithmetic representations see [Litt, Proposition 3.1.1](https://arxiv.org/pdf/1809.03524#page=9). The Lean proof works with abstract groups and the specific adjoint of the variation. It does not invoke the étale fundamental group.

1. The [trace pairing](ZilberPink/MLCoefficients.lean) separates elements of the span of the loop matrices. Invariance of trace makes conjugation on the labels a multiplicative linear action on this span. Every linear relation survives conjugation by testing against the other matrices.
2. [Differentiated polynomial equations](ZilberPink/ATExponential.lean) describe the complex Lie algebra. In the reverse direction iterate the invariant differential operator on polynomials vanishing on the group and use the exponential curve. [Change of field and density](ZilberPink/ATMonodromy.lean) preserve the description by saturated integral columns.
3. [The structure constants](ZilberPink/AMConstants.lean) are integral. The [adjoint embedding](ZilberPink/AMChange.lean) identifies the moving space with the tangent space of its own matrix closure over any characteristic-zero field. Restriction gives exactly the prescribed action on $N$. [Uniqueness](ZilberPink/AMUnique.lean) follows because conjugation is determined on the span, which contains the adjoint image. The [lattice](ZilberPink/ATFrameLattice.lean) comes from the integral span of the geometric matrices.
4. [Semisimplicity and nondegeneracy of the Killing form](ZilberPink/AYMonodromy.lean) persist over every characteristic-zero field. [The action](ZilberPink/AYExtension.lean) preserves this form and a finite-index normal subgroup fixes all Lie ideals over that field.
5. To obtain containment in the geometric closure, [differentiate the bracket equations](ZilberPink/AZTangent.lean). The Killing form shows that [every derivation is inner](ZilberPink/AZDerivation.lean). Thus the complex Lie algebra of the bracket automorphism group [lies in the moving monodromy Lie algebra](ZilberPink/AZBracketGroup.lean). Exponential coordinates and finiteness of the number of connected components give a [finite bound on cosets](ZilberPink/AZCosets.lean). A tuple violating this bound over another characteristic-zero field would give finitely many separating polynomials. [Specializing their coefficients and the matrices together](ZilberPink/AZFieldBound.lean) preserves the nonzero tests and all vanishing tests on integral loops. The [resulting subgroup](ZilberPink/AZAdjoint.lean) contains $N$ and has finite index. This last step needs only inclusion of the loop matrices in $\sigma(N)$.

[A separate criterion](ZilberPink/ATRealization.lean) uses the character of the original variation. Its action on the moving Lie algebra [matches the integral matrices of the moving loops](ZilberPink/ATLoop.lean). [Finite character orbit descends to a subrepresentation](ZilberPink/AOMatrixOrbit.lean) of a semisimple matrix representation. The [curve comparison](ZilberPink/AOCurve.lean) spells out the surjectivity, trace equivariance and semisimplicity required for that descent.

**Open in §4.** Construct and compare the geometric étale system, obtain finite Galois orbit and realize the passage to a finite-index subgroup by the appropriate changes of field and cover. To interpret the closure above as the manuscript's connected inner group $J$, one needs the identification of that closure with $J$ on the chosen cover. Extension over an integral model and punctual purity of the moving sheaf also remain open. The group-theoretic results alone cannot supply the arithmetic returns needed in §2.

## The identity on the square

[Existence of the Betti square](ZilberPink/ASBetti.lean) holds for the moving variation on any smooth base in the model. The target of §4.3 is a weight-zero triple with a cyclic vector as in [EZP, Definition 6.5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1696-L1705). The proof here constructs the Betti system directly from the two-sided span of the loops.

- Embed the span of the loop matrices of $W$ in the lower left block of the endomorphisms of the two pullbacks of $W$. Equality of the generic and monodromy Lie algebras [puts the generic group in algebraic monodromy](ZilberPink/ASGeneric.lean). Left and inverse right multiplication therefore preserve the span. [Intersect with the reference lattice](ZilberPink/ASSquare.lean) to get a polarized integral variation on $X\times X$.
- At $(z,z)$ the [identity vector](ZilberPink/ASSeed.lean) is integral and [of type $(0,0)$](ZilberPink/ASHodge.lean). Moving the second argument alone generates the span. [Diagonal loops fix the vector](ZilberPink/ASDiagonal.lean). An intertwiner acts both by left and by right multiplication by its value at the identity. Hence the commutant is commutative and the simple constituents [occur without repetition](ZilberPink/ASSimple.lean).
- [The bracket](ZilberPink/ASRecover.lean) gives an injective integral matrix intertwining every diagonal loop. It intertwines the [Hodge tori transported along every path](ZilberPink/ASCarry.lean), giving a local rational Hodge subobject in the diagonal pullback. On a base model stable over the algebraic numbers, [finiteness on the arithmetic powers of this square](ZilberPink/ASCriterion.lean) suffices for finiteness of optima on the original variation.

### The square over the coefficient field

The [two orbit criteria for the square](ZilberPink/AVSCriterion.lean) use the same moving image hypotheses as above. They construct the square and its group action together. There is no separate comparison hypothesis for the square.

Write $K$ for the coefficient field, $\rho$ for the extension to $H$ and $L_K$ for the $K$-span of $\sigma(N)$. The [fiber product](ZilberPink/AVSAction.lean) is $H\times_{H/N}H$. Each pair $(g,h)$ acts on $L_K$ by
$$
T\ \longmapsto\ \rho(h)\,T\,\rho(g^{-1}).
$$
The [comparison isomorphism](ZilberPink/AVSEquiv.lean) uses the same integral retraction as the Betti square. It works over any characteristic-zero field when the span of $\sigma(N)$ agrees with the span of the integral loop matrices. If in addition the geometric image contains the loop matrices and the extension lies in its polynomial closure, [the square action in these coordinates](ZilberPink/AVSRealization.lean) has the following properties.

- On $N\times N$ it [agrees with each square loop](ZilberPink/AVSTransport.lean) whose two factor matrices correspond. [Both coordinate axes](ZilberPink/AVSLoop.lean) realize every pair of loop matrices. Exact image comparison over $\mathbb Q$ and dense comparison over $\mathbb Q_p$ [pass to the square](ZilberPink/AVSComparison.lean). The $p$-adic action is continuous.
- The [geometric action](ZilberPink/AVSInvariant.lean) is semisimple with distinct simple constituents and a cyclic integral identity vector. The full action is in its [polynomial closure](ZilberPink/AVSPolynomial.lean), so it preserves each geometric invariant subspace. Every diagonal pair fixes the identity and respects the [same integral bracket embedding](ZilberPink/AVSDiagonal.lean) as on the Betti side.
- Pairs with equal image in $H/N$ permute the matrices of $\sigma(N)$. Their [integral span](ZilberPink/AVSLattice.lean) gives a full invariant lattice over $\mathbb Z$ or $\mathbb Z_p$ containing the identity. The [trace-orthogonal projector](ZilberPink/AVSProjector.lean) onto $L_K$ is [defined over $\mathbb Q$](ZilberPink/AVSProjectMap.lean) and [commutes with both group actions](ZilberPink/AVSProjectAction.lean), including the generic group actions over $\mathbb C$.

After [extension to an algebraically closed coefficient field](ZilberPink/AVSScalarExtension.lean), each [eigenvalue of $(g,h)$ on the square](ZilberPink/AVSPurity.lean) has the form $\beta/\alpha$, with $\alpha$ an eigenvalue of $\rho(g)$ and $\beta$ one of $\rho(h)$. The proof does not require diagonalizability. If all eigenvalues of both matrices are algebraic and have absolute value one under every complex embedding, [the same holds for the square](ZilberPink/AVSWeightZero.lean). This transfers a given weight-zero condition for individual pairs. It does not construct Frobenius elements or prove the hypothesis for them.

The construction permits any complex reference point. It leaves the comparison with arithmetic fundamental groups and sections at algebraic points open. A compatible vector in the filtered de Rham realization, filtered descent in §5 and the arithmetic estimates on powers also remain open.

## Circle twists and horizontal flags

The alternative route in §7.3 extends a grading from one fiber. The manuscript also cites [Esnault–Kerz, Theorem 1.1](https://arxiv.org/pdf/2408.13910v5#page=2) for the extension step. There are two separate implications here.

1. Suppose the untwisted transport restricts irreducibly to a normal subgroup and the reference rotations intertwine a continuous circle of real flat twists on that subgroup. If the twists preserve the determinants of all transports and the twist at $1$ is the original system, [the rotations extend uniquely to real flat identifications](ZilberPink/RTGraded.lean). On the full group the discrepancy is scalar by irreducibility. Its determinant is one, so continuity makes it constant in the circle parameter.
2. Start with an integral lattice atlas, pointwise polarized splittings and overlap compatibility. On a chart at every point suppose the rotation $U_\zeta$ satisfies
   $$
   dU_\zeta(v)=\big((1-\zeta)\theta(v)+(1-\zeta^{-1})\eta(v)\big)U_\zeta
   $$
   with $\theta$ complex linear in $v$. [The circle law](ZilberPink/RHConnection.lean) forces the lowering and raising identities. [Extracting a differentiable frame](ZilberPink/RHRotation.lean) only uses differentiability of the rotations. The filtration-lowering part of its logarithmic derivative gives a [holomorphic horizontal frame](ZilberPink/RHFrame.lean), using [Cauchy integration in several variables](ZilberPink/RHAnalytic.lean). [Assembly](ZilberPink/RHLattice.lean) gives a variation on the given atlas.

The first conclusion does **not** supply the second hypothesis. Construction of the harmonic metric and its twists, compatibility giving a pointwise circle action and polarization, and the differential equation in the charts still have to be proved. The family and finite-cover hypotheses of §7 and the path-geometric presentation also remain open.
