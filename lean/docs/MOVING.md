# Separating the moving and fixed parts

One [Lean implication](../ZilberPink/EAConclusion.lean) is

```lean
arithmeticFiniteness_of_moving :
  MovingInputs → NoncompactGeometry → ArithmeticFiniteness
```

**Both premises are open in general.** The first concerns an arithmetic realization of just the moving part and finiteness on powers of the realizing variation. The second concerns transported Hodge loci and the singular preimage at the original level. The [quotient guide](QUOTIENT.md) explains why compact bases need no second premise. Neither statement has been added as an axiom.

For the [transfer from a monodromy comparison](#reduction-using-the-monodromy-on-the-total-space), see the last reduction below.

The [manuscript](../../integral-zilber-pink.pdf), §9.1, uses simple factors and the moving adjoint of algebraic monodromy. Lean gives a different argument for fixed factors. Its main steps are below. Write $a(Z)$ for orbit dimension, $p(Z)$ for period dimension and $e(Z)=a(Z)-\dim Z$ for the optimality defect.

## Changing weight

For a pure variation $V$, [End](../ZilberPink/ENVariation.lean) has weight zero. It uses the full lattice of integral matrices and the polarization induced from that of $V$. It has the same $a$ and [the same $p$](../ZilberPink/ENPeriod.lean) on every irreducible subvariety. In particular $e$ and its optima agree. On a smooth base the [special and numerical classes](../ZilberPink/EAClasses.lean) agree as well. This argument does not compare the singularities of images in two different quotients.

For a list of pure variations of possibly different weights, [the simultaneous torus](../ZilberPink/MXFrame.lean) acts with a *single* parameter on every summand. Its [rational hull](../ZilberPink/ARTorusHull.lean) is the smallest rational algebraic subgroup containing these operators. [Conjugation block by block](../ZilberPink/MXRank.lean) maps the complex points and Lie algebra onto those for the sum of the individual endomorphism variations. Entries use the inverse of the **whole** matrix, so are regular on GL. The derivative is the commutator. Bracketing with diagonal matrix units [detects every filtration-lowering entry](../ZilberPink/EAParabolic.lean).

Thus the [joint orbit dimension](../ZilberPink/MXSlots.lean) is preserved, and [the increment inequality of §8.3](../ZilberPink/MXProjection.lean) applies to these lists. Relations between summands survive. No additivity of the individual dimensions is asserted. This result does not treat extensions in mixed Hodge structures. See [the comparison guide](COMPARISON.md#orbit-increments-and-fibers) for the reliance on the strategy of EZP, Lemma 6.2.

## An integral derived variation

Choose a reference fiber and write $G$ for the generic group and $\mathfrak g$ for its complex Lie algebra. [Based markings](../ZilberPink/AVBased.lean) put the transported flags in one orbit and the transitions in the monodromy group. The [commutator span](../ZilberPink/EADerived.lean) $[\mathfrak g,\mathfrak g]$ is rational and invariant by conjugation under both groups.

[Integral saturation](../ZilberPink/EASaturation.lean) uses Smith normal form to obtain an integer matrix with an integral left inverse and the prescribed complex column space. The [subsystem construction](../ZilberPink/AVVariation.lean) gives a polarized integral variation of weight zero. [Horizontality](../ZilberPink/AVHorizontal.lean) follows by projecting suitable columns of a horizontal frame. The [original markings](../ZilberPink/AVOriginal.lean) carry the resulting flat integral inclusions.

For a Hodge grading $H_x$ and tangent $T$ to the point group, $[T,H_x]$ belongs to the derived span. A substructure containing just these brackets [detects the original filtered rank](../ZilberPink/EARecover.lean). A tangent killed by the induced action has $[T,H_x]=0$ and hence lies in the parabolic. Strictness and surjectivity on Lie algebras imply equality of orbit dimensions. This proves the [derived variation theorem](../ZilberPink/EAAdjoint.lean) without assuming a decomposition into simple factors.

## Fixed part

In the reference markings consider all subspaces of the derived space arising from saturated [subsystems](../ZilberPink/AVVariation.lean) of period rank zero. Such systems have locally constant filtrations in flat coordinates. Their point groups may have positive orbit dimension.

- Even [overlapping fixed subspaces](../ZilberPink/FFStationary.lean) can be combined. There is a [largest one](../ZilberPink/FFLargest.lean) in the given markings. Its [polarization-orthogonal complement](../ZilberPink/AVComplement.lean) in the derived space is again realized by a saturated subsystem. The two lattices need only span the derived space over $\mathbb C$.
- [Every variation on a smooth irreducible base has such a split](../ZilberPink/EASplit.lean). Write $W$ for the remainder and $C$ for the period-zero part. The remainder has no nonzero [period-zero subsystem](../ZilberPink/EAMaximal.lean) in its given markings. The direct sum $W\oplus C$ has the original $a$, $e$ and special subvarieties.
- [Zero period rank implies finite monodromy](../ZilberPink/FMEquivalence.lean). On a smooth compact base the converse holds too. The [compact proof](../ZilberPink/FMFixed.lean) uses [maximum modulus](../ZilberPink/FMMaximum.lean) on transported vectors and induction on the Hodge indices. It proves equality of the transported layers for arbitrary paths. This equivalence concerns a whole variation.

**Unconditional cases.** If $a_W(S)\le1$, then all closed inputs have finitely many optima and the original numerical class is empty. At an arithmetic level on a smooth compact base [both finiteness conclusions follow](../ZilberPink/EAFinite.lean). More generally, a [period-zero quotient](../ZilberPink/EALow.lean) whose orbit dimension is within one of that of the whole system suffices. For example, one may add a period-zero summand of arbitrary rank to a moving variation of the same weight and rank at most three. The bound follows from the spread of the point orbit dimensions. It needs no independence of the two systems.

## Algebraic monodromy

Write $H$ for the [full Zariski closure in GL](../ZilberPink/MOMatrixGroup.lean) of the loop matrices in the reference fiber. We use $\mathfrak h=\operatorname{Lie}H$. The [finite-index argument](../ZilberPink/MHIndex.lean) gives $\mathfrak h\subseteq\mathfrak g$ on every smooth base. [Inclusion in the derived Lie algebra](../ZilberPink/MDMonodromy.lean) also holds without compactness. On any invariant subspace the determinant of an integral isometry in $G$ has absolute value one, by polarization. The same holds on all conjugate subspaces. The polynomial determinant thus takes only finitely many values, by a rational spanning argument. Differentiating gives trace zero on the invariant subspaces. These traces detect the central complement to $[\mathfrak g,\mathfrak g]$. Neither inclusion requires $H\subseteq G$.

On a smooth compact base the [fixed part theorem for individual vectors](../ZilberPink/FAFixedPart.lean) holds in every weight. For a vector with finite monodromy orbit, taking its component of type $(p,w-p)$ commutes with transport along every path. To prove it, maximize the signed polarization energy of the projection to $F^p$ over all transported splittings. Locally there are only finitely many transported vectors. On a holomorphic arc the first nonconstant terms of normalized sections of the two opposed steps must be in the adjacent layers, by transversality. In the [energy identity](../ZilberPink/FAEnergy.lean) the quadratic error then has strictly positive leading sign, uniformly in phase. A maximum would force the real part of a holomorphic function to have a strict local maximum. This proves [local constancy at the maximum](../ZilberPink/FAArc.lean), which propagates along paths. This argument concerns Hodge projections. It does not prove the separate estimate on filtered connections in §3 of the manuscript.

### The fixed part without compactness

The [general theorem](../ZilberPink/NFFixedPart.lean) treats finite-orbit vectors of any pure weight on every smooth irreducible quasi-projective base in the coordinate model. For the classical flat-section result and its history, see [Schmid, Theorem 7.22](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/schmid.pdf#page=64), who credits Griffiths in the compact case and Deligne in the geometric case. Here is how the proof obtains the boundedness needed at infinity.

Take a nonzero real vector $v$ and let $N_p$ be the squared Hodge norm of its $p$-component. The two adjacent signed projection energies add to $N_p$. Choose a finite set of indices containing all occupied indices and their neighbors, stable under $p\mapsto w-p$. Give index $p$ the weight $k_p=1+2\epsilon(w-2p)$ there and zero elsewhere. Give the cut at $p$ the coefficient $\mu_p=k_p+k_{p-1}$. Since $N_{w-p}=N_p$, the [weighted projection energies](../ZilberPink/NFMass.lean) sum to $N=\sum_p N_p>0$.

On a horizontal arc take the first common order $n$ at which any normalized section for these cuts varies. Write the resulting energy change as
$$
N(z)-N(0)=\operatorname{Re}(z^n A(z))+|z^n|^2 R(z,c),
\qquad |c|=1,
$$
where $A$ is holomorphic and $R$ is continuous at $(0,c)$ for each phase. The [paired coefficients](../ZilberPink/NFWeights.lean) satisfy $(1+2\epsilon)(\mu_{p+1}^2+\mu_{w-p+1}^2)<8$ on every occupied layer for one sufficiently small positive $\epsilon$. The paired error weights add to four. [Cauchy–Schwarz](../ZilberPink/NCCauchy.lean) then gives the strict [polarization estimate](../ZilberPink/NFPencil.lean)
$$
(1+2\epsilon)|A(0)|^2<4N(0)R(0,c)
$$
for every phase. The power $-N^{-\epsilon}$ is bounded above by zero. Its [local quadratic lower bound](../ZilberPink/NFSupport.lean) absorbs the phase-dependent loss into the real part of a holomorphic square. Thus even after adding a harmonic germ, a local maximum forces [stationarity of the projections](../ZilberPink/NAFrame.lean).

Maximize over the finite orbit at each point. This gives a continuous function satisfying the maximum test on every plot of complex dimension one. On a [punctured affine line](../ZilberPink/NBMaximum.lean) logarithmic barriers give constancy. [Maximizing over the fibers of a generic projection](../ZilberPink/NPMaximum.lean) gives attainment on the quasi-projective base. Local stationarity then [propagates along paths](../ZilberPink/NGFixedPart.lean). Real and imaginary parts recover arbitrary complex vectors. In particular [period rank zero is equivalent to finite monodromy](../ZilberPink/NFFinite.lean) on every smooth base. No nilpotent orbit theorem or boundary compactification is assumed here.

### Splitting and semisimplicity

[Normalization](../ZilberPink/MONormal.lean) uses only the weight-zero fixed-vector property. Apply it to the square of an integral line detector for $H$, projected into a weight-zero tensor variation. Monodromy acts on the line by signs. The projected square is fixed and retains the squares of all detector coordinates. Along the Hodge circle continuity recovers the signs. The radial part acts by scalars. Rationality of the normalizer and change of marking give $G\subseteq N(H)$.

[Split the adjoint variation](../ZilberPink/MOSplit.lean) into integral subsystems on $\mathfrak h$ and its orthogonal complement in $\mathfrak g$. The complement is invariant under monodromy. Its bracket with $\mathfrak h$ lies in both spaces, hence vanishes. [Commutation](../ZilberPink/MAFiniteCriterion.lean) is equivalent to finite monodromy on the subsystem, using finiteness of the components of $H$. This gives period rank zero. The two subsystems together recover the original orbit dimensions, optimality defect and special subvarieties. Their individual dimensions need not add on subvarieties.

On the first subsystem, the [generic and monodromy Lie algebras agree](../ZilberPink/MOFull.lean). Indeed the complement commutes with $\mathfrak h$, so both infinitesimal actions on $\mathfrak h$ have the same image. The [image comparison](../ZilberPink/MIFull.lean) and finite-index inclusion give equality. We retain the original quotient when testing singularity.

In fact [every derived split](../ZilberPink/MJDerived.lean) has moving space $\mathfrak h$. Its largest fixed space is the centralizer of $\mathfrak h$ inside $[\mathfrak g,\mathfrak g]$. The [Lie algebra](../ZilberPink/MLLieSemisimple.lean) and the [representation](../ZilberPink/MLSmooth.lean) of monodromy are semisimple. The Weil operator conjugates the inverse of a loop matrix to its adjoint for a positive Hermitian form. Invariant subspaces therefore have invariant orthogonal complements. The trace pairing separates the span of the loop matrices over [any characteristic-zero field](../ZilberPink/MLCoefficients.lean), also for [finite-index subgroups](../ZilberPink/MLFiniteIndex.lean). In §4 the dense realization and Galois invariance of the character still require separate proofs.

### Small or full moving orbit

For a [local representation](../ZilberPink/MKPeriod.lean) of $V$ on a variation $C$ of period rank zero on $Z$, strictness and differentiation of the Hodge torus on a plot give $p_V(Z)+a_C(Z)\le a_V(Z)$. Apply this to a fixed summand in either split. Then $p_V(Z)\le a_W(Z)$ for the moving summand $W$, and [the numerical class is empty](../ZilberPink/MKAdjoint.lean) whenever $p_V(S)=a_W(S)$.

If $a_W(S)\le1$ and the chosen domain level preserves $\mathfrak h$, [both classes are empty](../ZilberPink/SMDomain.lean). This includes levels contained in $G$ and the arithmetic level generated by monodromy and the integral domain group. The [local proof](../ZilberPink/SMSmall.lean) fixes the projected flag on the constant part. The residual slice has dimension at most one. At positive period rank this gives a smooth curve germ at every attained value, also in the finite quotient. No claim about regularity at unattained points is needed.

**Small monodromy.** The moving lattice has rank $\dim\mathfrak h$. If this is at most three, its orbit dimension is at most one. The numerical class is empty at every level. Even at levels that need not preserve the moving space, [both finiteness conclusions hold](../ZilberPink/MOSmall.lean) on every smooth compact base at every allowed level. The same conclusions [hold on a Zariski open](../ZilberPink/MOExtension.lean) with a specified compact extension of the variation. [Loop transport on the open](../ZilberPink/GOMonodromy.lean) gives the same monodromy group. The closure of the image in the common quotient also agrees. [Full period dimension on such an open](../ZilberPink/GOCompactExtension.lean) therefore suffices, even when the open maps only densely to the quotient.

## Why finitely many constant samples suffice

In general $a_{W\oplus C}(Z)-a_W(Z)$ can depend on $Z$. First [replace](../ZilberPink/FFPeriodZero.lean) a period-zero summand by a constant fiber $C_z$ for the local quotient argument. For a finite list $L$ of source points, form the constant sum $W_L$ of the fibers of $W$ at those points. Consider the [subspace](../ZilberPink/FFAxes.lean)

$$
K_L=\{T\in\mathfrak{gl}(C_z)\mid (0,T)\in\operatorname{Lie}\mathrm{MT}(W_L\oplus C_z)\}.
$$

Adjoining one more point can only shrink $K_L$ because forgetting the slot maps joint Lie algebras into one another. [Select a point whenever the dimension decreases](../ZilberPink/FFMinimum.lean). This stops with $|L|+\dim K_L\le\dim\operatorname{Lie}\mathrm{MT}(C_z)$. Adjoining **any** fiber $W_x$ then gives the same subspace. Strictness gives

$$
a_{W\oplus W_L\oplus C_z}(Z)-a_{W\oplus W_L}(Z)
=\dim K_L-\dim(K_L\cap F^0\mathfrak{gl}(C_z)).
$$

The shift is constant on every $Z$ **after adjoining the samples**. Deleting the samples implies finiteness for the original pair by inclusion of optima. There is no claim of an additive formula or equality of optima for the original pair before adjoining them. Separately, a local Hodge quotient with [locally constant Lie kernel dimension](../ZilberPink/FFKernelDimension.lean) gives a [constant shift](../ZilberPink/FFShift.lean) directly.

## The remaining arithmetic step

On a smooth irreducible model $B$ stable over $\overline{\mathbb Q}$, let $U$ be a pure variation. [`ArithmeticJointFinite`](../ZilberPink/BFArithmetic.lean) requires finiteness of the optima on **every** arithmetic closed input of $D\times B^i$, for any smooth stable parameter model $D$ and any $i$. The variation is the joint sum of $U$ from the $B$ slots.

[Lean proves equivalence](../ZilberPink/BFTransfer.lean) with finiteness on all closed inputs of every simultaneous pullback of $U$ by a finite list of regular maps from a smooth irreducible complex model. The proof uses the [high power argument](COMPARISON.md#powers-and-complex-inputs) and graphs. **The arithmetic hypothesis still requires independent justification.** Stability of $B$ is insufficient. There is no field-of-definition condition on the selected points, the constant summand or the maps.

Two geometric routes can supply the hypothesis in [`MovingInputs`](../ZilberPink/EAConclusion.lean).

1. Use the split constructed above. Only when the moving rank is at least four, the moving period rank is positive and the moving orbit dimension exceeds one, require a [realization](../ZilberPink/EARealization.lean) of $W$ on a smooth cover as a local rational Hodge quotient of a simultaneous pullback of $U$. Require `ArithmeticJointFinite` for that $U$. The [cover transfer](../ZilberPink/EACover.lean) needs a surjective regular map with finite fibers. Its proof uses dimension preservation for relative image closures.
2. Use [a different split on a cover](../ZilberPink/AACover.lean). It suffices that the two subspaces be disjoint and their sum contain the brackets with the grading. The summand of period rank zero need not be maximal. The moving summand can be realized on a further cover.

When there is a single map into $B$, [a separate sufficient condition](../ZilberPink/FFArithmetic.lean) uses `ArithmeticPowerFinite` on the product of the ambient projective space of the source with $k+1$ copies of $B$. Here $k$ bounds $\dim\operatorname{Lie}\mathrm{MT}(C_z)$. That condition still tests high powers of this product.

A second [implication](../ZilberPink/TRConclusion.lean) weakens the required quotient to a [local representation](../ZilberPink/TRRepresentation.lean). The ambient and target weights may differ. Near each point a single rational regular group homomorphism intertwines all the tori. [Adjoining the target](../ZilberPink/TRProjection.lean) preserves the orbit dimensions of the larger system. Forgetting the other slots gives inclusion of optima in the required direction.

[Explicit tensor constructions](../ZilberPink/TSGenerated.lean) can use arbitrary finite sums and products, duals, Tate twists and repeated rational subquotients. The [local version](../ZilberPink/TSVariation.lean) gives a local representation. A [pointwise version](../ZilberPink/TSArithmetic.lean) transfers finiteness to an already given polarized pure variation. For a list of weights the estimate on the joint powers is equivalent to the one for the sum of the individual endomorphism variations. No construction of the target variation from a connection or general theorem about Tannakian categories is implicit.

## Reduction using the monodromy on the total space

For a class `P` of weight-zero variations on smooth irreducible models the [§7–9 implication](../ZilberPink/MRConclusion.lean) is

```lean
arithmeticFiniteness_of_loopRealizations P :
  RealizesMoving P → ArithmeticPowers P → NoncompactGeometry → ArithmeticFiniteness
```

**No class with both arithmetic properties has been constructed in general.** For the cases left by the dimension reductions, the first premise asks for a [realization](../ZilberPink/MRCover.lean) of the moving adjoint. The second asks for `ArithmeticJointFinite` in that class. The third asks for algebraicity of transported Hodge loci and a proper closed singular preimage at the original integral arithmetic level.

1. [On a finite cover](../ZilberPink/MVPullback.lean) the relative index of the loop image is bounded by the cardinality of the reference fiber. The monodromy Lie algebra is unchanged. The saturated moving lattices agree by integral changes of basis compatible with transitions. Here the regular map must be a covering map for the classical topology and have finite fibers.
2. Compare two existing polarized variations of the same weight on the cover. A [single complex linear map](../ZilberPink/MRSpan.lean) on matrices must send the first transport matrix to the second for **every based loop**. It is automatically rational on the span of these matrices. [Normalization in the joint system](../ZilberPink/MRConjugation.lean) makes this restriction equivariant for simultaneous Hodge conjugation. [The preimage of the second monodromy Lie algebra](../ZilberPink/MRLift.lean) inside the first span gives a Hodge subquotient of the first endomorphism system.
3. The [bracket isomorphism](../ZilberPink/MMIdentification.lean) recovers a moving adjoint from its own moving adjoint. Thus a loop comparison **with** the pulled-back moving system suffices. An [injective intertwiner or equality of all loop traces](../ZilberPink/MRInclusion.lean) gives such a comparison. The original intertwiner need not be a Hodge morphism. The transfer uses a local rational representation and the constant samples above.

For semisimple representations the [character determines the representation](../ZilberPink/MNRepresentation.lean) in characteristic zero. The [rational descent](../ZilberPink/MNDescent.lean) and [transport comparison](../ZilberPink/MNTransport.lean) give a flat rational identification for variations with equal loop traces. In weight zero, if the monodromy and generic Lie algebras agree on both sides, this identification preserves the Hodge filtrations. The difference of the grading operators centralizes the monodromy Lie algebra and belongs to it, so is zero. No identification of integral lattices or polarizations is implied by trace equality.

[Esnault–Kerz, Theorem 1.1](https://arxiv.org/pdf/2408.13910v5#page=2), cited in the manuscript, gives an extension theorem under hypotheses on the family and the orbit of the fiber system. The Lean transfer starts with the total variation already present. It proves neither that extension theorem nor a path-geometric presentation as in Proposition 7.1.

Another [sufficient implication](../ZilberPink/NFMonodromy.lean) is

```lean
arithmeticFiniteness_of_fullMonodromy :
  FullLieArithmetic → NoncompactGeometry → ArithmeticFiniteness
```

Here the first premise concerns only weight-zero systems of rank at least four and orbit dimension at least two whose generic and monodromy Lie algebras agree. It asks for a representation on a cover and arithmetic finiteness on powers of the ambient system. The earlier premise `NoncompactFixedPart` has now been proved.

See [the realization guide](REALIZATION.md) for extension over the character stabilizer, the Betti system on the square and reconstruction from compatible circle twists.

## Comparison with the manuscript

For normality see [André, §5, Theorem 1](https://www.numdam.org/article/CM_1992__82_1_1_0.pdf#page=11), [EZP, §6.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1404-L1417) on fixed parts and [EZP, Lemma 6.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1602-L1659) on level. Proposition 9.1 of the manuscript uses a decomposition by rational simple factors and particular fibers of the moving adjoint. The argument by shrinking $K_L$ is an alternative proof of the transfer. It does not recover the individual simple-factor quotients.

An arithmetic realization of the system used in Proposition 7.1 and the required arithmetic estimate on powers remain to be proved here. See the [scope table](../SCOPE.md) for §§2–7 and the [graph estimates](COMPARISON.md) for §8.
