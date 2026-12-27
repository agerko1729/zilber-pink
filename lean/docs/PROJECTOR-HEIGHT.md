# The full Lie projector and intrinsic height

The [trace discriminant of the full Hodge endomorphism order on $\operatorname{End}(V_x)$](ORDERS.md) is polynomially comparable to both quantities here. The constants are uniform for a fixed variation. The comparison also works with auxiliary projectors giving the exact filtered rank for the bound on intrinsic height. A projector certifying only some strict loss need not give the exact rank.

For arithmetic estimates involving the base point see [comparisons on tensor lines](HEIGHT.md). This page compares two measures of the Hodge structure itself.

Let $V$ be an integral polarized pure variation of rank $r$ on a smooth irreducible coordinate model. For each irreducible closed subvariety $Y$, measure its generic Hodge tensors by the least simultaneous integer bound (at least two) $H(Y)$ on the lengths of integral spanning vectors in the prescribed tensor formats. The lengths are measured by the polarization at a point of maximal group dimension in $Y$. Let $D(Y)$ be the least positive integer clearing the orthogonal projector onto the full point Lie space at such a point.

[The bound](../ZilberPink/PointBounds/Height.lean), `RationalAdvance.lieDenominator_le_intrinsicHeight`, is

$$
\exists C=C(V)\quad \forall Y,\qquad D(Y)\le C H(Y)^{9r^2}.
$$

[The converse bound](../ZilberPink/PointBounds/Comparison.lean), `RationalAdvance.intrinsicHeight_le_lieDenominator`, is

$$
\exists C'=C'(V)\quad \forall Y,\qquad H(Y)\le C' D(Y)^{6N^2},
$$

where $N$ is the dimension of the largest prescribed tensor format. Thus the two quantities are polynomially comparable.

[The definition of the intrinsic height](../ZilberPink/AATHeight.lean) uses lengths of spanning vectors. These vectors need only span over $\mathbb C$. [The least denominator](../ZilberPink/RationalAdvanceMax.lean) refers to the projector in the native integral marking at each maximal point. These comparisons require neither an arithmetic model nor compactness. They give no independent bound on either quantity over exceptional subvarieties.

## From tensor lengths to projector denominators

1. [Detect the point group](../ZilberPink/DetectorLength.lean) by one nonzero integral Hodge vector $v$ of length $O_V(H(Y))$ in one of finitely many tensor representations $\rho$.
2. Pair with $v$ by the polarization and clear a fixed denominator. This gives an integral covector $z$ with $z(v)\ne 0$. The kernel of the integral test
   $$
   X\longmapsto z(v)\,d\rho(X)v-z(d\rho(X)v)\,v
   $$
   is the point Lie space. The test commutes with the two Weil actions. In [orthonormal coordinates](../ZilberPink/PointBounds/TensorTests.lean), its entries are bounded by $O_V(H(Y)^3)$.
3. Compose the test with its adjoint for the rational polarizations. Clearing the polarizations gives an integral matrix $A$ on the original endomorphism lattice. In orthonormal coordinates it is a scalar multiple of a Gram matrix. The proof uses the bound $O_V(H(Y)^9)$ on the entries in that frame. The projector annihilates the image of $A$ and fixes its kernel.
4. [Cayley–Hamilton](../ZilberPink/PointBounds/Kernel.lean) shows that a nonzero coefficient of the characteristic polynomial of $A$ clears the projector. Similarity preserves all coefficients, so their sizes can be estimated in orthonormal coordinates. Finally, integral path transport lets the constants depend on the polarization at just one reference point.

## From projector denominators to tensor lengths

Fix a tensor format of dimension $n$ and a total weight. Work in a marking where the denominator of the Lie projector is $d=D(Y)$.

1. The Hodge tensors satisfy linear equations for the point Lie algebra. In nonzero weights the [infinitesimal character](../ZilberPink/PointBounds/Character.lean) must be subtracted. It vanishes in weight zero. The [tests in an orthonormal frame](../ZilberPink/PointBounds/InvariantTests.lean) and Cayley–Hamilton yield a projector onto the complex span of the integral Hodge tensors. It is self-adjoint for the tensor polarization. An integer $b$ with $0<|b|\le C d^{3n}$ clears it.
2. Write $L$ for the cleared projector and $R$ for the integral matrix of a fixed positive multiple of the polarization. Then $L^2=bL$ and $L^\top R=RL$. [Factor the image over the integers](../ZilberPink/PointBounds/Spanning.lean) to obtain integral matrices $V_0,W$ with $V_0W=L$ and $WV_0=bI_s$, where $s\le n$. The Gram matrix $G=V_0^\top R V_0$ is positive definite. Multiplying $G$ by $W\,\mathrm{adj}(R)\,W^\top$ gives $b^2\det(R)I_s$. The second matrix has nonzero integral determinant. Thus $|\det G|\le (b^2|\det R|)^s$.
3. [Minkowski's theorem applied to tilted boxes](../ZilberPink/PointBounds/Lattice.lean) gives integer vectors spanning the coefficient space whose squared lengths for $G$ are at most $C_s(1+|\det G|)^2$. The images under $V_0$ span the Hodge space. Take an independent subfamily, then a common bound for the prescribed formats. This gives exponent $6n^2$ on $d$ in the length bound for one format.

## Local integer matrices

`RationalAdvance.near_integer_columns` gives one constant near each base point, uniform in both the nearby point $y$ and every $Y$ containing $y$. It produces $r^2$ integral matrices with entries of absolute value at most $C D(Y)$ in this local marking. Their complex span is closed under brackets, contains the point Lie algebra and grading at $y$, and has filtered rank equal to the generic orbit dimension of $Y$. This local bound on entries uses the local Weil metric. The global denominator bound above uses similarity invariance.

## Bounds from individual factors and pairs

Fix a finite list $L$ of variations of the same weight on a smooth base, and an irreducible closed input $Y$. Write $a_U$ for Hodge orbit dimension and $D_U$ for the denominator of the full Lie projector of $U$. Set $W=\bigoplus L$.

[**Theorem**](../ZilberPink/HodgeHeight/Pairs.lean) (`denominator_of_losing_pairs`). There are nonnegative integers $C,e$ such that for every irreducible closed $Z\subseteq Y$ and integer $N\ge 1$, the following two tests imply $D_W(Z)\le C N^e$.

1. For every $U$ in $L$ with $a_U(Z)<a_U(Y)$, require $D_U(Z)\le N$.
2. For each two-entry sublist $[U,V]$, put $J=U\oplus V$. Require $D_J(Z)\le N$ if **both** $a_J(Z)<a_J(Y)$ and $a_J(Z)<a_U(Z)+a_V(Z)$.

The entries are taken in list order. The theorem allows repetitions, arbitrary adjoint levels, and dependencies already present on $Y$. There is no simplicity or optimality hypothesis. Applying [the global count](GLOBAL-COUNTS.md) with a smaller exponent gives `degree_optima_of_losing_pairs`. Among source optima of $W$ in $Y$ meeting the two tests, the sum of projective degrees is at most $C_{L,Y,\varepsilon} N^\varepsilon$ for every $\varepsilon>0$.

**Proof.** At a common generic point of $Z$ use the following induction.

- For a sublist whose orbit dimension on $Z$ equals its generic value on $Y$, the denominator is unchanged. For [two blocks of additive orbit dimension](../ZilberPink/HodgeHeight/AdditiveSums.lean), their direct sum of Lie algebras gives an auxiliary space of the required filtered rank. The product of their denominators clears its projector.
- For [three blocks](../ZilberPink/HodgeHeight/PairConstraints.lean), impose each pair's Lie algebra as a constraint, leaving the third block free. Brackets and projection onto the derived ideals show that the intersection has the same image modulo the flag stabilizer as the joint Lie algebra. This proves equality of filtered ranks. It makes no identification of centers.
- [Bound the projector of the intersection](../ZilberPink/HodgeHeight/Intersections.lean). Clear denominators in the complements of the three lifted projectors. The sum of their squares has kernel equal to the intersection in a common positive metric. A characteristic polynomial coefficient bounds the denominator of its kernel projector. The [exact filtered rank estimate](../ZilberPink/HodgeHeight/ExactRank.lean) now bounds the denominator for the actual joint Lie algebra.

For a longer list take the tail as the third block. Each pair then uses a shorter list. The [open arithmetic estimate](ISOLATION.md#two-arithmetic-estimates) must supply $N$ in terms of the field degree of a point.

## Finiteness below a fixed cutoff

For every fixed $N$ [the following families are finite](../ZilberPink/PointBounds/Certificates.lean).

- All special subvarieties $Y$ with $D(Y)\le N$.
- In any fixed Zariski closed subset $A$ of the base, all relative optima $Y$ with $D(Y)\le N$.

The proof uses [non-density for bounded projector certificates](../ZilberPink/GradingProjectorBound.lean). For each irreducible container, its strict subvarieties in one of these families have smaller generic orbit dimension. Apply non-density to their union and use Noetherian induction on each irreducible component of its closure.

Every subvariety has a special enlargement with the same generic group dimension. This enlargement preserves intrinsic height and admits the same clearing integer. Hence `bounded_intrinsic_of_denominator` gives a bound on $H(Y)$ whenever $D(Y)\le N$, uniform over all $Y$. This gives a second, qualitative proof of boundedness, independent of the lattice estimate. The [earlier bounded-height theorem](../ZilberPink/SmoothIntrinsicHeight.lean) uses short detecting lines directly.

The [curve estimate](COUNTING.md) gives rates as the cutoff grows. A uniform bound on the denominators of all relevant optima remains open. Finiteness at each fixed cutoff does not assert finiteness of the union over cutoffs.
