# Arithmetic descent for full period dimension and small domains

## Full period dimension in arbitrary rank

Write $a(X)$ for the dimension of the generic Hodge domain, $p(X)$ for the period dimension and $a(x)$ for the point orbit dimension. Here *CM* means $a(x)=0$. A CM point need not be a special singleton when the period fibers have positive dimension.

**[Every special subvariety descends if $p(X)=a(X)$](../ZilberPink/CMFilling.lean).** The source must be stable over $\overline{\mathbb Q}$. Full period dimension requires no surjectivity onto the domain quotient. Critical points, singular special subvarieties and positive-dimensional period fibers are allowed. The proof assumes neither properness of the period map nor arithmeticity of the variation. It gives no finiteness bound.

### Why the local calculation yields descent

1. [Rank-zero flags](../ZilberPink/CMGenericFlags.lean) are classically dense in the polarized domain. Perturb the imaginary grading inside the real Lie algebra. A nearby rational element is a conjugate of a perturbation commuting with the grading. Its rational centralizer preserves the nearby filtration. The [local section](../ZilberPink/CMGenericSection.lean) and [density theorem](../ZilberPink/CMGenericDensity.lean) transfer the result to any irreducible $Y$ with $p(Y)=a(Y)$. For the related argument on Shimura varieties see [J. S. Milne, *Introduction to Shimura Varieties*, Lemmas 13.3 and 13.5](https://www.jmilne.org/math/xnotes/svi.pdf#page=117).
2. First assume $d=\dim X=a(X)$ and period rank $d$ at a CM point $x$. A rational element of its point group fixes the central flag. The nearby translated flags give a [graph](../ZilberPink/CMReturnGraph.lean) in $X\times X$. By [countability and analytic continuation](../ZilberPink/CMMatchRank.lean), the entire graph germ lies in a single special subvariety of orbit dimension at most $d$. Both projections are dominant, so this [correspondence descends](../ZilberPink/BKUCrossArithmetic.lean). Its dimension is at most $d$ by [isolation of the period fiber](../ZilberPink/BKUImmersedCM.lean).
3. The algebraic correspondence may have several branches at $(x,x)$. The [branch lemma](../ZilberPink/ArithmeticModelBranch.lean) puts the germ of the arithmetic envelope of $(x,x)$ on the chosen graph. For each coordinate projection into dimension $d+1$ extending a fixed projection of rank $d$, take an equation over $\overline{\mathbb Q}$ and an algebraic transverse direction. Its [root at the origin cannot split locally along specializations](../ZilberPink/ArithmeticBranch.lean). The common projection identifies the parameters from the individual lifts.
4. Thus the rational element fixes the flags locally near $x$ along its arithmetic envelope. Positive orbit dimension there would give a rational element violating this conclusion. [It follows that $x$ is algebraic](../ZilberPink/CMChartArithmetic.lean). For a special subvariety, one algebraic point suffices by the [arithmetic point criterion](../ZilberPink/BKUAnchorSpecials.lean). Compare [Saito and Schnell, *Fields of definition of Hodge loci*](https://arxiv.org/abs/1408.2488).
5. If the source dimension $d$ is larger, [adjoin Legendre variations](../ZilberPink/BKUFullChart.lean) in weight zero on a stable open. The added differentials eliminate the kernel and increase orbit dimension by at most $d-a(X)$ on any subvariety. For a special $Y$ through $x$ the codimension inequality gives $a(Y)+d-a(X)\le\dim Y$. The [immersive case](../ZilberPink/CMGenericArithmetic.lean) now supplies nearby algebraic CM points. In particular, [algebraic CM points are classically dense on the base](../ZilberPink/CMSubmersive.lean).

### What happens at critical points

Density on the base alone cannot show descent for a special subvariety contained in the critical locus. Here is the additional argument.

1. [Rational translates](../ZilberPink/CMOrbitDensity.lean) of any marked flag are dense in its orbit under the real identity component. The [tangent calculation](../ZilberPink/CMOrbitVelocity.lean) uses rational curves from CM tori and the density of CM flags. It spans the directions needed modulo the stabilizer of the filtration.
2. A rational translate of the flag at a critical point $x$ is attained at a submersive point $y$. A [local section with parameters](../ZilberPink/CMOrbitRecovery.lean) recovers nearby matches, including directions in period fibers. They lie in a [single special correspondence](../ZilberPink/CMDominantMatch.lean) through $(x,y)$ with dominant projections and joint orbit dimension at most $a(X)$.
3. On the arithmetic envelope of the correspondence both projections preserve orbit dimension on **every** irreducible subvariety. Apply this first to the point $(x,y)$, then to its arithmetic envelope. The two point dimensions agree, and so do the two envelope dimensions. At $y$ the point and envelope have equal orbit dimensions by local descent. This proves equality at $x$. The [point criterion](../ZilberPink/BKUFieldSpecials.lean) gives descent for all special subvarieties.

### Sums and the remaining estimate

A [source with full period dimension](../ZilberPink/BKUFillingSources.lean) for a term consists of a same-weight variation on a possibly different stable model and a regular map from the given base that commutes with all automorphisms fixing $\overline{\mathbb Q}$. Its pullback must locally represent the term in the sense of Hodge structures. The period dimension condition $p=a$ is imposed on the original source. Arbitrary finite sums of these terms have arithmetic special subvarieties, as do their ordinary powers with an extra stable parameter base. The proof uses independent external products of the sources. The maps to those sources need not be dominant or independent.

For the [rational point test](../ZilberPink/BKUNonfilling.lean), let $L$ be a list on a principal open defined over $\mathbb Q$, let $K$ retain precisely its terms admitting such a source, and let $E$ be the arithmetic envelope of the complex input $Y$. There are no residual points unless

$$
a_L(Y)-a_K(Y)>\max\{1,\dim E-p_K(E)\}.
$$

Assume the rational point test. For each fixed list and input, one denominator bound supplies **at least one** detecting ordered pair at each residual point. Its first term lies outside $K$ and has positive directed loss. The pair can vary with the point, and both terms may coincide. Conversely, this bound on the specified short lists, together with the separate estimate at algebraic points, implies the rational point test. Both estimates remain **open**. The extra trace or realization hypothesis for passage to arbitrary complex parameters also remains open. See [the definitions of the residual locus](JOINT.md) and [the general complex estimate](FACTORS.md).

## Domains of dimension at most one

**[Lean proves](../ZilberPink/BKUHeckeField.lean) that every special subvariety is defined over $\overline{\mathbb Q}$ if the base is stable over $\overline{\mathbb Q}$ and the generic Hodge domain has dimension at most one.** In particular this holds for lattice rank at most three. In the domain-dimension statement, both the base dimension and the lattice rank are unrestricted. There is no assumption of an arithmetic connection, a proper period map or a choice of level.

The base is a smooth irreducible complex quasi-projective coordinate model. Stability means that the embedded base is invariant under field automorphisms fixing $\overline{\mathbb Q}$ pointwise. Descent gives finite homogeneous equations over $\overline{\mathbb Q}$ for each subvariety relative to this model. There is no assertion that its conjugates are special or that one number field works for the family.

Descent removes an obstruction in the [arithmetic route to Zilber–Pink](../THEOREM.md#uniform-projector-bounds-for-pairs). It permits infinitely many special points. The bound at algebraic points is **still open**. So is the [general estimate over complex parameters](FACTORS.md).

### From a fixed flag to an algebraic point

Write $a_V(Y)$ for the generic flag-orbit dimension on $Y$, and $p_V(Y)$ for the period-image dimension. The hypothesis on $a_V(X)$ is essential to this argument. On a curve with $a_V(X)=1$, suppose $a_V(x)=0$.

1. Every field derivative of the [Hodge grading](../ZilberPink/BKUTorusGrade.lean) at $x$ belongs both to the Lie algebra of the point group and to the image of commutation with the grading. At orbit dimension zero the Lie algebra commutes with the grading. Since the grading is semisimple, the derivative vanishes. Thus the grading has algebraic entries. [Products over its conjugates](../ZilberPink/BKUTorusProduct.lean) and interpolation give [Zariski density of rational elements](../ZilberPink/BKUTorusDensity.lean) in the complex point group.
2. A [rational element](../ZilberPink/BKUTorusReturn.lean) fixes the flag at $x$ but moves flags arbitrarily close to $x$. Otherwise the generic group would commute with the grading and have orbit dimension zero. In a local complex curve chart of the flag orbit, open mapping gives [nearby matches](../ZilberPink/BKUReturnMatch.lean), even at ramification points. Both coordinates can avoid $x$, and they can be distinct.
3. View the rational operator as an off-diagonal homomorphism in the external square. Near $(x,x)$, matched flags force the joint point group to commute with this homomorphism. Its centralizer cuts the generic Lie algebra properly. The [transported locus](../ZilberPink/BKUHeckeClosed.lean) is Zariski closed and every irreducible subvariety in it has smaller orbit dimension.
4. There are finitely many irreducible components. [One component](../ZilberPink/BKUHeckeComponent.lean) contains both $(x,x)$ and an off-diagonal pair with both coordinates different from $x$. Each projection is dominant. This proper component in the surface is therefore a curve. By [descent for dominant divisors](../ZilberPink/BKUCrossArithmetic.lean) it is defined over $\overline{\mathbb Q}$. Its [finite intersection with the diagonal](../ZilberPink/BKUHeckeReturn.lean) contains the entire orbit of $(x,x)$ under automorphisms fixing $\overline{\mathbb Q}$. Hence $x$ is algebraic.

This argument is related to the use of Hecke correspondences. The element need not lie in monodromy or in an integral level. The proof needs neither a global graph description nor finite surjective projections. For the extra requirements on a correspondence in the period-image setting see [Baldi, Klingler and Ullmo, Definition 3.24 and Corollary 3.25](https://arxiv.org/pdf/2107.08838#page=10). For Hecke correspondences on canonical models of Shimura varieties see [Orr, Corollary 5.3 and proof](https://arxiv.org/pdf/1812.06819#page=11).

### From curves to arbitrary bases

A proper special subvariety has codimension at most the drop in orbit dimension. When $a_V(X)\le1$, every such subvariety is a divisor. Choose algebraic values for [local coordinates along the divisor](../ZilberPink/BKUCutCurveProjection.lean). On the [fiber](../ZilberPink/BKUCutCurveFiber.lean) of those coordinates, a [smooth stable curve](../ZilberPink/BKUCutCurveModel.lean) meets the divisor and leaves its closed transported locus. The construction assumes no field of definition for the divisor. The selected point on the curve has a [strict orbit drop](../ZilberPink/BKUCutCurveDrop.lean) for the pulled-back VHS. It is algebraic by the curve theorem. Its image is algebraic by equivariance.

[One algebraic point suffices](../ZilberPink/BKUAnchorSpecials.lean) for descent of a special subvariety. Compare [Saito and Schnell, Theorem 1](https://arxiv.org/pdf/1408.2488#page=1) for components of the weight-zero Hodge locus, and [Klingler, Otwinowska and Urbanik, Theorem 1.12(a) and Corollary 1.13(a)](https://arxiv.org/pdf/2010.03359#page=5) for weakly non-factor special subvarieties and the simple adjoint case. See [the scope of the comparison](ENVELOPES.md). None of these theorems is imported as an axiom.

### External products and sums on one base

Suppose each of two stable sources satisfies $p_i(X_i)=a_i(X_i)\le1$ and both systems have the same weight. For a special subvariety of their external sum in codimension at least two, the joint orbit dimension must vanish. Hence the individual orbit dimensions vanish. They stay zero on the arithmetic envelope by individual descent. A divisor dominant over both factors descends by the product monodromy theorem. Any other divisor is the full inverse image of a divisor on one factor. Full monodromy **orbit dimension** on the unrestricted factor gives [additivity in this case](../ZilberPink/BKUReturnProductRank.lean). This proves [descent on the product](../ZilberPink/BKUReturnProduct.lean).

[Descent for lists and powers](../ZilberPink/BKUReturnSpecials.lean) follows by testing pairs. Each term may come from a different such stable source by an equivariant regular map. Dominance of these maps is unnecessary. The joint orbit can have dimension greater than one. Adding an arbitrary stationary factor of positive orbit dimension can destroy descent. See the [counterexample and bounds](JOINT.md#adjoining-a-period-zero-system).

### Exact point test for this class

The [equivalence for Zilber–Pink](../ZilberPink/BKUSmallRoute.lean) is

```lean
BKU.smallPullbacks_iff : BKU.SmallPullbacks ↔ RankOneProducts.ShortPointTest
```

On the left, take any list on any stable smooth model $B$ with a common weight. Each term must have $a_i(B)\le1$ **or** $p_i(B)=0$. The sum must satisfy [Zilber–Pink after every regular pullback](../ZilberPink/PullbackZilberPink.lean), including from complex models, at every admissible level. This formulation uses the reduced analytic period closures. It gives the [proper period map conclusion](../THEOREM.md#three-choices-of-scope) at those levels. On the right, test only lists of weight zero, with $p_i(B)=a_i(B)\le1$ for each term and $p(B)=a(B)$ for the sum. Take an arithmetic irreducible subvariety $Y$ of dimension $d$ and a list of length $k$ with

$$
0<d<k\le2(d+1),\qquad a(Y)=k.
$$

Here $a$ and $p$ refer to the sum. The [open assertion](../ZilberPink/BKUReturnPointExact.lean) is that the algebraic points $x\in Y$ satisfying

$$
a(x)+d+1=k
$$

are Zariski nondense in $Y$. There is no maximal period dimension assumption on $Y$. This is an equivalence for the **whole class**. In particular, the general arithmetic projector estimate alone would suffice for that class, without a trace or realization hypothesis.

[Joint finiteness](../ZilberPink/BKUReturnPointShort.lean) for the class is equivalent to the same point test. The argument places individually filling sources on a product and retains the original parameters to obtain an equivariant injective graph. A short sublist detects dense point drops. [Deleting terms with zero additional orbit dimension on $Y$](../ZilberPink/BKUReturnPointBasis.lean) leaves the point ranks unchanged there. Larger excess survives deleting another term. Induction therefore needs only the first strict threshold. To pass from points to subvarieties the proof adjoins translated Legendre endomorphism variations and slices using algebraic points of orbit dimension zero.

For an **individual** list, [another reduction](../ZilberPink/BKUReturnPointApplication.lean) replaces the terms by their endomorphism variations and adjoins the usual Legendre endomorphism variation on an independent line. Nondensity of algebraic strict point drops on all arithmetic irreducible inputs in all ordinary powers of the enlarged system suffices for finiteness of complex optima of the original sum. The point-test equivalence here concerns the enlarged system.
