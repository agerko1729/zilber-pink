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

## Finiteness below a fixed cutoff

For every fixed $N$ [the following families are finite](../ZilberPink/PointBounds/Certificates.lean).

- All special subvarieties $Y$ with $D(Y)\le N$.
- In any fixed Zariski closed subset $A$ of the base, all relative optima $Y$ with $D(Y)\le N$.

The proof uses [non-density for bounded projector certificates](../ZilberPink/GradingProjectorBound.lean). For each irreducible container, its strict subvarieties in one of these families have smaller generic orbit dimension. Apply non-density to their union and use Noetherian induction on each irreducible component of its closure.

Every subvariety has a special enlargement with the same generic group dimension. This enlargement preserves intrinsic height and admits the same clearing integer. Hence `bounded_intrinsic_of_denominator` gives a bound on $H(Y)$ whenever $D(Y)\le N$, uniform over all $Y$. This gives a second, qualitative proof of boundedness, independent of the lattice estimate. The [earlier bounded-height theorem](../ZilberPink/SmoothIntrinsicHeight.lean) uses short detecting lines directly.

The [curve estimate](COUNTING.md) gives rates as the cutoff grows. A uniform bound on the denominators of all relevant optima remains open. Finiteness at each fixed cutoff does not assert finiteness of the union over cutoffs.
