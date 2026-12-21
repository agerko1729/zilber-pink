# Arithmetic descent for Hodge domains of dimension at most one

**[Lean proves](ZilberPink/BKUHeckeField.lean) that every special subvariety is defined over $\overline{\mathbb Q}$ if the base is stable over $\overline{\mathbb Q}$ and the generic Hodge domain has dimension at most one.** In particular this holds for lattice rank at most three. In the domain-dimension statement, both the base dimension and the lattice rank are unrestricted. There is no assumption of an arithmetic connection, a proper period map or a choice of level.

The base is a smooth irreducible complex quasi-projective coordinate model. Stability means that the embedded base is invariant under field automorphisms fixing $\overline{\mathbb Q}$ pointwise. Descent gives finite homogeneous equations over $\overline{\mathbb Q}$ for each subvariety relative to this model. There is no assertion that its conjugates are special or that one number field works for the family.

Descent removes an obstruction in the [arithmetic route to Zilber–Pink](THEOREM.md#the-open-estimate). It permits infinitely many special points. The bound at algebraic points is **still open**. So is the [general estimate over complex parameters](FACTORS.md).

## From a fixed flag to an algebraic point

Write $a_V(Y)$ for the generic flag-orbit dimension on $Y$, and $p_V(Y)$ for the period-image dimension. The hypothesis on $a_V(X)$ is essential to this argument. On a curve with $a_V(X)=1$, suppose $a_V(x)=0$.

1. Every field derivative of the [Hodge grading](ZilberPink/BKUTorusGrade.lean) at $x$ belongs both to the Lie algebra of the point group and to the image of commutation with the grading. At orbit dimension zero the Lie algebra commutes with the grading. Since the grading is semisimple, the derivative vanishes. Thus the grading has algebraic entries. [Products over its conjugates](ZilberPink/BKUTorusProduct.lean) and interpolation give [Zariski density of rational elements](ZilberPink/BKUTorusDensity.lean) in the complex point group.
2. A [rational element](ZilberPink/BKUTorusReturn.lean) fixes the flag at $x$ but moves flags arbitrarily close to $x$. Otherwise the generic group would commute with the grading and have orbit dimension zero. In a local complex curve chart of the flag orbit, open mapping gives [nearby matches](ZilberPink/BKUReturnMatch.lean), even at ramification points. Both coordinates can avoid $x$, and they can be distinct.
3. View the rational operator as an off-diagonal homomorphism in the external square. Near $(x,x)$, matched flags force the joint point group to commute with this homomorphism. Its centralizer cuts the generic Lie algebra properly. The [transported locus](ZilberPink/BKUHeckeClosed.lean) is Zariski closed and every irreducible subvariety in it has smaller orbit dimension.
4. There are finitely many irreducible components. [One component](ZilberPink/BKUHeckeComponent.lean) contains both $(x,x)$ and an off-diagonal pair with both coordinates different from $x$. Each projection is dominant. This proper component in the surface is therefore a curve. By [descent for dominant divisors](ZilberPink/BKUCrossArithmetic.lean) it is defined over $\overline{\mathbb Q}$. Its [finite intersection with the diagonal](ZilberPink/BKUHeckeReturn.lean) contains the entire orbit of $(x,x)$ under automorphisms fixing $\overline{\mathbb Q}$. Hence $x$ is algebraic.

This argument is related to the use of Hecke correspondences. The element need not lie in monodromy or in an integral level. The proof needs neither a global graph description nor finite surjective projections. For the extra requirements on a correspondence in the period-image setting see [Baldi, Klingler and Ullmo, Definition 3.24 and Corollary 3.25](https://arxiv.org/pdf/2107.08838#page=10). For Hecke correspondences on canonical models of Shimura varieties see [Orr, Corollary 5.3 and proof](https://arxiv.org/pdf/1812.06819#page=11).

## From curves to arbitrary bases

A proper special subvariety has codimension at most the drop in orbit dimension. When $a_V(X)\le1$, every such subvariety is a divisor. Choose algebraic values for [local coordinates along the divisor](ZilberPink/BKUCutCurveProjection.lean). On the [fiber](ZilberPink/BKUCutCurveFiber.lean) of those coordinates, a [smooth stable curve](ZilberPink/BKUCutCurveModel.lean) meets the divisor and leaves its closed transported locus. The construction assumes no field of definition for the divisor. The selected point on the curve has a [strict orbit drop](ZilberPink/BKUCutCurveDrop.lean) for the pulled-back VHS. It is algebraic by the curve theorem. Its image is algebraic by equivariance.

[One algebraic point suffices](ZilberPink/BKUAnchorSpecials.lean) for descent of a special subvariety. Compare [Saito and Schnell, Theorem 1](https://arxiv.org/pdf/1408.2488#page=1) for components of the weight-zero Hodge locus, and [Klingler, Otwinowska and Urbanik, Theorem 1.12(a) and Corollary 1.13(a)](https://arxiv.org/pdf/2010.03359#page=5) for weakly non-factor special subvarieties and the simple adjoint case. See [the scope of the comparison](ENVELOPES.md). None of these theorems is imported as an axiom.

## External products and sums on one base

Suppose each of two stable sources satisfies $p_i(X_i)=a_i(X_i)\le1$ and both systems have the same weight. For a special subvariety of their external sum in codimension at least two, the joint orbit dimension must vanish. Hence the individual orbit dimensions vanish. They stay zero on the arithmetic envelope by individual descent. A divisor dominant over both factors descends by the product monodromy theorem. Any other divisor is the full inverse image of a divisor on one factor. Full monodromy **orbit dimension** on the unrestricted factor gives [additivity in this case](ZilberPink/BKUReturnProductRank.lean). This proves [descent on the product](ZilberPink/BKUReturnProduct.lean).

[Descent for lists and powers](ZilberPink/BKUReturnSpecials.lean) follows by testing pairs. Each term may come from a different such stable source by an equivariant regular map. Dominance of these maps is unnecessary. The joint orbit can have dimension greater than one. Adding an arbitrary stationary factor of positive orbit dimension can destroy descent. See the [counterexample and bounds](JOINT.md#adjoining-a-period-zero-system).

## Exact point test for this class

The [equivalence for Zilber–Pink](ZilberPink/BKUSmallRoute.lean) is

```lean
BKU.smallPullbacks_iff : BKU.SmallPullbacks ↔ RankOneProducts.ShortPointTest
```

On the left, take any list on any stable smooth model $B$ with a common weight. Each term must have $a_i(B)\le1$ **or** $p_i(B)=0$. The sum must satisfy [Zilber–Pink after every regular pullback](ZilberPink/PullbackZilberPink.lean), including from complex models, at every admissible level. This formulation uses the reduced analytic period closures. It gives the [proper period map conclusion](THEOREM.md#three-choices-of-scope) at those levels. On the right, test only lists of weight zero, with $p_i(B)=a_i(B)\le1$ for each term and $p(B)=a(B)$ for the sum. Take an arithmetic irreducible subvariety $Y$ of dimension $d$ and a list of length $k$ with

$$
0<d<k\le2(d+1),\qquad a(Y)=k.
$$

Here $a$ and $p$ refer to the sum. The [open assertion](ZilberPink/BKUReturnPointExact.lean) is that the algebraic points $x\in Y$ satisfying

$$
a(x)+d+1=k
$$

are Zariski nondense in $Y$. There is no maximal period dimension assumption on $Y$. This is an equivalence for the **whole class**. In particular, the general arithmetic projector estimate alone would suffice for that class, without a trace or realization hypothesis.

[Joint finiteness](ZilberPink/BKUReturnPointShort.lean) for the class is equivalent to the same point test. The argument places individually filling sources on a product and retains the original parameters to obtain an equivariant injective graph. A short sublist detects dense point drops. [Deleting terms with zero additional orbit dimension on $Y$](ZilberPink/BKUReturnPointBasis.lean) leaves the point ranks unchanged there. Larger excess survives deleting another term. Induction therefore needs only the first strict threshold. To pass from points to subvarieties the proof adjoins translated Legendre endomorphism variations and slices using algebraic points of orbit dimension zero.

For an **individual** list, [another reduction](ZilberPink/BKUReturnPointApplication.lean) replaces the terms by their endomorphism variations and adjoins the usual Legendre endomorphism variation on an independent line. Nondensity of algebraic strict point drops on all arithmetic irreducible inputs in all ordinary powers of the enlarged system suffices for finiteness of complex optima of the original sum. The point-test equivalence here concerns the enlarged system.
