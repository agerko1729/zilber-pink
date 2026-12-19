# Separating the moving and fixed parts

One [Lean implication](ZilberPink/EAConclusion.lean) is

```lean
arithmeticFiniteness_of_moving :
  MovingInputs → NoncompactGeometry → ArithmeticFiniteness
```

**Both premises are open in general.** The first concerns an arithmetic realization of just the moving part and finiteness on powers of the realizing variation. The second concerns transported Hodge loci and the singular preimage at the original level. The [quotient guide](QUOTIENT.md) explains why compact bases need no second premise. Neither statement has been added as an axiom.

The [manuscript](../integral-zilber-pink.pdf), §9.1, uses simple factors and the moving adjoint of algebraic monodromy. Lean gives a different argument for fixed factors. Its main steps are below. Write $a(Z)$ for orbit dimension, $p(Z)$ for period dimension and $e(Z)=a(Z)-\dim Z$ for the optimality defect.

## Changing weight

For a pure variation $V$, [End](ZilberPink/ENVariation.lean) has weight zero. It uses the full lattice of integral matrices and the polarization induced from that of $V$. It has the same $a$ and [the same $p$](ZilberPink/ENPeriod.lean) on every irreducible subvariety. In particular $e$ and its optima agree. On a smooth base the [special and numerical classes](ZilberPink/EAClasses.lean) agree as well. This argument does not compare the singularities of images in two different quotients.

For a list of pure variations of possibly different weights, [the simultaneous torus](ZilberPink/MXFrame.lean) acts with a *single* parameter on every summand. Its [rational hull](ZilberPink/ARTorusHull.lean) is the smallest rational algebraic subgroup containing these operators. [Conjugation block by block](ZilberPink/MXRank.lean) maps the complex points and Lie algebra onto those for the sum of the individual endomorphism variations. Entries use the inverse of the **whole** matrix, so are regular on GL. The derivative is the commutator. Bracketing with diagonal matrix units [detects every filtration-lowering entry](ZilberPink/EAParabolic.lean).

Thus the [joint orbit dimension](ZilberPink/MXSlots.lean) is preserved, and [the increment inequality of §8.3](ZilberPink/MXProjection.lean) applies to these lists. Relations between summands survive. No additivity of the individual dimensions is asserted. This result does not treat extensions in mixed Hodge structures. See [the comparison guide](COMPARISON.md#orbit-increments-and-fibers) for the reliance on the strategy of EZP, Lemma 6.2.

## An integral derived variation

Choose a reference fiber and write $G$ for the generic group and $\mathfrak g$ for its complex Lie algebra. [Based markings](ZilberPink/AVBased.lean) put the transported flags in one orbit and the transitions in the monodromy group. The [commutator span](ZilberPink/EADerived.lean) $[\mathfrak g,\mathfrak g]$ is rational and invariant by conjugation under both groups.

[Integral saturation](ZilberPink/EASaturation.lean) uses Smith normal form to obtain an integer matrix with an integral left inverse and the prescribed complex column space. The [subsystem construction](ZilberPink/AVVariation.lean) gives a polarized integral variation of weight zero. [Horizontality](ZilberPink/AVHorizontal.lean) follows by projecting suitable columns of a horizontal frame. The [original markings](ZilberPink/AVOriginal.lean) carry the resulting flat integral inclusions.

For a Hodge grading $H_x$ and tangent $T$ to the point group, $[T,H_x]$ belongs to the derived span. A substructure containing just these brackets [detects the original filtered rank](ZilberPink/EARecover.lean). A tangent killed by the induced action has $[T,H_x]=0$ and hence lies in the parabolic. Strictness and surjectivity on Lie algebras imply equality of orbit dimensions. This proves the [derived variation theorem](ZilberPink/EAAdjoint.lean) without assuming a decomposition into simple factors.

## Fixed part

In the reference markings consider all subspaces of the derived space arising from saturated [subsystems](ZilberPink/AVVariation.lean) of period rank zero. Such systems have locally constant filtrations in flat coordinates. Their point groups may have positive orbit dimension.

- Even [overlapping fixed subspaces](ZilberPink/FFStationary.lean) can be combined. There is a [largest one](ZilberPink/FFLargest.lean) in the given markings. Its [polarization-orthogonal complement](ZilberPink/AVComplement.lean) in the derived space is again realized by a saturated subsystem. The two lattices need only span the derived space over $\mathbb C$.
- [Every variation on a smooth irreducible base has such a split](ZilberPink/EASplit.lean). Write $W$ for the remainder and $C$ for the period-zero part. The remainder has no nonzero [period-zero subsystem](ZilberPink/EAMaximal.lean) in its given markings. The direct sum $W\oplus C$ has the original $a$, $e$ and special subvarieties.
- [Zero period rank implies finite monodromy](ZilberPink/FMEquivalence.lean). On a smooth compact base the converse holds too. The [compact proof](ZilberPink/FMFixed.lean) uses [maximum modulus](ZilberPink/FMMaximum.lean) on transported vectors and induction on the Hodge indices. It proves equality of the transported layers for arbitrary paths. This equivalence concerns a whole variation.

**Unconditional cases.** If $a_W(S)\le1$, then all closed inputs have finitely many optima and the original numerical class is empty. At an arithmetic level on a smooth compact base [both finiteness conclusions follow](ZilberPink/EAFinite.lean). More generally, a [period-zero quotient](ZilberPink/EALow.lean) whose orbit dimension is within one of that of the whole system suffices. For example, one may add a period-zero summand of arbitrary rank to a moving variation of the same weight and rank at most three. The bound follows from the spread of the point orbit dimensions. It needs no independence of the two systems.

## Algebraic monodromy

Write $H$ for the [full Zariski closure in GL](ZilberPink/MOMatrixGroup.lean) of the loop matrices in the reference fiber. We use $\mathfrak h=\operatorname{Lie}H$. The [finite-index argument](ZilberPink/MHIndex.lean) gives $\mathfrak h\subseteq\mathfrak g$ on every smooth base. [Inclusion in the derived Lie algebra](ZilberPink/MDMonodromy.lean) also holds without compactness. On any invariant subspace the determinant of an integral isometry in $G$ has absolute value one, by polarization. The same holds on all conjugate subspaces. The polynomial determinant thus takes only finitely many values, by a rational spanning argument. Differentiating gives trace zero on the invariant subspaces. These traces detect the central complement to $[\mathfrak g,\mathfrak g]$. Neither inclusion requires $H\subseteq G$.

On a smooth compact base the [fixed part theorem for individual vectors](ZilberPink/FAFixedPart.lean) holds in every weight. For a vector with finite monodromy orbit, taking its component of type $(p,w-p)$ commutes with transport along every path. To prove it, maximize the signed polarization energy of the projection to $F^p$ over all transported splittings. Locally there are only finitely many transported vectors. On a holomorphic arc the first nonconstant terms of normalized sections of the two opposed steps must be in the adjacent layers, by transversality. In the [energy identity](ZilberPink/FAEnergy.lean) the quadratic error then has strictly positive leading sign, uniformly in phase. A maximum would force the real part of a holomorphic function to have a strict local maximum. This proves [local constancy at the maximum](ZilberPink/FAArc.lean), which propagates along paths. This argument concerns Hodge projections. It does not prove the separate estimate on filtered connections in §3 of the manuscript.

[Normalization](ZilberPink/MONormal.lean) uses only the weight-zero fixed-vector property. Apply it to the square of an integral line detector for $H$, projected into a weight-zero tensor variation. Monodromy acts on the line by signs. The projected square is fixed and retains the squares of all detector coordinates. Along the Hodge circle continuity recovers the signs. The radial part acts by scalars. Rationality of the normalizer and change of marking give $G\subseteq N(H)$.

[Split the adjoint variation](ZilberPink/MOSplit.lean) into integral subsystems on $\mathfrak h$ and its orthogonal complement in $\mathfrak g$. The complement is invariant under monodromy. Its bracket with $\mathfrak h$ lies in both spaces, hence vanishes. [Commutation](ZilberPink/MAFiniteCriterion.lean) is equivalent to finite monodromy on the subsystem, using finiteness of the components of $H$. On a compact base this gives period rank zero. The two subsystems together recover the original orbit dimensions, optimality defect and special subvarieties. Their individual dimensions need not add on subvarieties.

On the first subsystem, the [generic and monodromy Lie algebras agree](ZilberPink/MOFull.lean). Indeed the complement commutes with $\mathfrak h$, so both infinitesimal actions on $\mathfrak h$ have the same image. The [image comparison](ZilberPink/MIFull.lean) and finite-index inclusion give equality. We retain the original quotient when testing singularity.

**Small monodromy.** The moving lattice has rank $\dim\mathfrak h$. If this is at most three, its orbit dimension is at most one. Thus [both conclusions hold](ZilberPink/MOSmall.lean) on every smooth compact base at every allowed level. The same conclusions [hold on a Zariski open](ZilberPink/MOExtension.lean) with a specified compact extension of the variation. [Loop transport on the open](ZilberPink/GOMonodromy.lean) gives the same monodromy group. The closure of the image in the common quotient also agrees. [Full period dimension on such an open](ZilberPink/GOCompactExtension.lean) therefore suffices, even when the open maps only densely to the quotient.

## Why finitely many constant samples suffice

In general $a_{W\oplus C}(Z)-a_W(Z)$ can depend on $Z$. First [replace](ZilberPink/FFPeriodZero.lean) a period-zero summand by a constant fiber $C_z$ for the local quotient argument. For a finite list $L$ of source points, form the constant sum $W_L$ of the fibers of $W$ at those points. Consider the [subspace](ZilberPink/FFAxes.lean)

$$
K_L=\{T\in\mathfrak{gl}(C_z)\mid (0,T)\in\operatorname{Lie}\mathrm{MT}(W_L\oplus C_z)\}.
$$

Adjoining one more point can only shrink $K_L$ because forgetting the slot maps joint Lie algebras into one another. [Select a point whenever the dimension decreases](ZilberPink/FFMinimum.lean). This stops with $|L|+\dim K_L\le\dim\operatorname{Lie}\mathrm{MT}(C_z)$. Adjoining **any** fiber $W_x$ then gives the same subspace. Strictness gives

$$
a_{W\oplus W_L\oplus C_z}(Z)-a_{W\oplus W_L}(Z)
=\dim K_L-\dim(K_L\cap F^0\mathfrak{gl}(C_z)).
$$

The shift is constant on every $Z$ **after adjoining the samples**. Deleting the samples implies finiteness for the original pair by inclusion of optima. There is no claim of an additive formula or equality of optima for the original pair before adjoining them. Separately, a local Hodge quotient with [locally constant Lie kernel dimension](ZilberPink/FFKernelDimension.lean) gives a [constant shift](ZilberPink/FFShift.lean) directly.

## The remaining arithmetic step

On a smooth irreducible model $B$ stable over $\overline{\mathbb Q}$, let $U$ be a pure variation. [`ArithmeticJointFinite`](ZilberPink/BFArithmetic.lean) requires finiteness of the optima on **every** arithmetic closed input of $D\times B^i$, for any smooth stable parameter model $D$ and any $i$. The variation is the joint sum of $U$ from the $B$ slots.

[Lean proves equivalence](ZilberPink/BFTransfer.lean) with finiteness on all closed inputs of every simultaneous pullback of $U$ by a finite list of regular maps from a smooth irreducible complex model. The proof uses the [high power argument](COMPARISON.md#powers-and-complex-inputs) and graphs. **The arithmetic hypothesis still requires independent justification.** Stability of $B$ is insufficient. There is no field-of-definition condition on the selected points, the constant summand or the maps.

Two geometric routes can supply the hypothesis in [`MovingInputs`](ZilberPink/EAConclusion.lean).

1. Use the split constructed above. Only when the moving rank is at least four, the moving period rank is positive and the moving orbit dimension exceeds one, require a [realization](ZilberPink/EARealization.lean) of $W$ on a smooth cover as a local rational Hodge quotient of a simultaneous pullback of $U$. Require `ArithmeticJointFinite` for that $U$. The [cover transfer](ZilberPink/EACover.lean) needs a surjective regular map with finite fibers. Its proof uses dimension preservation for relative image closures.
2. Use [a different split on a cover](ZilberPink/AACover.lean). It suffices that the two subspaces be disjoint and their sum contain the brackets with the grading. The summand of period rank zero need not be maximal. The moving summand can be realized on a further cover.

When there is a single map into $B$, [a separate sufficient condition](ZilberPink/FFArithmetic.lean) uses `ArithmeticPowerFinite` on the product of the ambient projective space of the source with $k+1$ copies of $B$. Here $k$ bounds $\dim\operatorname{Lie}\mathrm{MT}(C_z)$. That condition still tests high powers of this product.

A second [implication](ZilberPink/TRConclusion.lean) weakens the required quotient to a [local representation](ZilberPink/TRRepresentation.lean). The ambient and target weights may differ. Near each point a single rational regular group homomorphism intertwines all the tori. [Adjoining the target](ZilberPink/TRProjection.lean) preserves the orbit dimensions of the larger system. Forgetting the other slots gives inclusion of optima in the required direction.

[Explicit tensor constructions](ZilberPink/TSGenerated.lean) can use arbitrary finite sums and products, duals, Tate twists and repeated rational subquotients. The [local version](ZilberPink/TSVariation.lean) gives a local representation. A [pointwise version](ZilberPink/TSArithmetic.lean) transfers finiteness to an already given polarized pure variation. For a list of weights the estimate on the joint powers is equivalent to the one for the sum of the individual endomorphism variations. No construction of the target variation from a connection or general theorem about Tannakian categories is implicit.

A third [implication](ZilberPink/MOConclusion.lean) uses the split on the actual monodromy Lie algebra.

```lean
arithmeticFiniteness_of_fullLie :
  FullLieArithmetic → NoncompactFixedPart → NoncompactGeometry → ArithmeticFiniteness
```

The first premise asks for a realization on a cover and the arithmetic estimate for each weight-zero system of rank at least four and orbit dimension at least two whose generic and monodromy Lie algebras agree. The second asks for [two consequences of the fixed part theorem](ZilberPink/MOFixedPart.lean) on each noncompact base. The third concerns Hodge loci and period-image singularities. On a compact base only the realization and estimate are needed.

## Comparison with the manuscript

For normality see [André, §5, Theorem 1](https://www.numdam.org/article/CM_1992__82_1_1_0.pdf#page=11), [EZP, §6.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1404-L1417) on fixed parts and [EZP, Lemma 6.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1602-L1659) on level. Proposition 9.1 of the manuscript uses a decomposition by rational simple factors and particular fibers of the moving adjoint. The argument by shrinking $K_L$ is an alternative proof of the transfer. It does not recover the individual simple-factor quotients.

The general fixed part theorem, an arithmetic realization of the system used in Proposition 7.1 and the required arithmetic estimate on powers remain to be proved here. See the [scope table](SCOPE.md) for §§2–7 and the [graph estimates](COMPARISON.md) for §8.
