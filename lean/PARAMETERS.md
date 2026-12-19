# Quantitatively separated parameters

Lean proves that every open coordinate polydisk contains a separated point. On a parametrized leaf with a regular tangent frame and a regular image map, it finds parameters with separated images arbitrarily close to an algebraic starting point. This gives the separation assertion of [§6.3 of the manuscript](../main.tex) in fixed affine coordinates. The namespace is `ZilberPink.Separation`.

## Which polynomials are tested?

Fix affine coordinates and a set $S\subseteq\mathbb C^d$. At each natural number $M$, [`affineTests d M`](ZilberPink/QPHeight.lean) includes every polynomial obtained from a polynomial $q$ over a number field $K$ by an embedding into $\mathbb C$ such that

$$
\deg q\le M,\qquad [K:\mathbb Q]\le M,\qquad
\frac{\operatorname{logHeight}_K(1,(q_\alpha)_{\alpha\in\operatorname{supp}q})}{[K:\mathbb Q]}\le M.
$$

Here $q_\alpha$ are the nonzero coefficients and $\deg$ is total degree. The logarithm is natural. Including $1$ bounds the scale of the coefficients. Each test has one common coefficient field, which may vary between tests.

[`SeparatedOn S y`](ZilberPink/QPHeight.lean) requires $y\in S$ and integers $c,M_0\ge0$ such that for **every** $M\ge M_0$ and **every** test $p$ at that scale,

$$
(\exists x\in S,\ p(x)\ne0)\quad\Longrightarrow\quad |p(y)|\ge\exp(-M^c).
$$

The definition implements the test in [§6](../main.tex) with Mathlib’s number field height. Rounding the exponent up to a natural number weakens the lower bound for $M\ge1$. The proof uses a larger list, [`ZilberPink.Precision.tests`](ZilberPink/HeightTests.lean), with individual base-two heights at scale $2M$. `affineTests_subset` proves the inclusion needed for counting. The results use fixed coordinates throughout. They do not establish invariance under a change of affine embedding. [`SeparatedOn.eq_zero_iff`](ZilberPink/QPGeneric.lean) proves that every polynomial over the algebraic numbers vanishing at $y$ vanishes on $S$.

## Open polydisks

[`exists_separated`](ZilberPink/QPTests.lean) gives a point $y$ arbitrarily close to any prescribed tuple. [`Separated.joint_logHeight`](ZilberPink/QPHeight.lean) gives the exponent $22+10d$ for all nonzero tests. `Separated.integer_bound` gives a constant $C$ depending on $y$ such that, for all natural numbers $D,H$ and every nonzero integer polynomial of degree at most $D$ with coefficients of magnitude at most $2^H$,

$$
|p(y)|\ge \exp\bigl(-(C+D+H)^{21+10d}\bigr).
$$

[The induction](ZilberPink/QPSeparated.lean) chooses coordinates one at a time, controlling the leading coefficient and avoiding small disks around roots. The polydisk argument alone gives no control over restrictions to a lower-dimensional analytic leaf.

## Regular images of leaves

Fix maps $g\colon\mathbb C^d\to\mathbb C^n$ and $F\colon\mathbb C^d\to\mathbb C^m$. Only their germs at zero matter. Here $g$ parametrizes the **source leaf** and $F$ is the composite with the manuscript's map to the parameter space. [§6.3](../main.tex) uses the letter $g$ for the latter map.

[`Curve.TangentFrame.exists_separatedOn_closure`](ZilberPink/QCLeaf.lean) has the following hypotheses.

* $g$ is holomorphic at $0$, and each coordinate of $g(0)$ is algebraic over $\mathbb Q$.
* $Dg(0)$ is injective. There is an $n\times d$ matrix $V(t)$ whose columns span a space containing the range of $Dg(t)$ for every $t$ sufficiently near $0$.
* Each entry of $V(t)$ and each coordinate of $F(t)$ is [a ratio of two polynomials in $g(t)$](ZilberPink/RegularRelations.lean) with algebraic coefficients and denominator nonzero near $0$.

Let $S$ be the common zero set in $\mathbb C^m$ of every polynomial over $\overline{\mathbb Q}$ vanishing on $F$ near $0$. **For every neighborhood $U$ of $0$, some $t\in U$ satisfies `SeparatedOn S (F t)`.** For a prescribed $S$, `TangentFrame.exists_separatedOn` requires $F(t)\in S$ near $0$ and that every such relation vanish on $S$. The theorem allows a critical point of the image map and a zero-dimensional image.

[Independent rows of $V$](ZilberPink/QCReparam.lean) give local coordinates on the source leaf. In those coordinates the derivatives of $g$ and of the [adjoined graph of $F$](ZilberPink/QCRegularImage.lean) are regular in the augmented tuple. For small rational $r>0$ the proof uses the arc

$$
z_i(t)=r\bigl(\exp(-t^{d+1}-t^{i+1})-1\bigr),\qquad 0\le i<d.
$$

[The arc and its limit](ZilberPink/QCCurve.lean) fit in any prescribed neighborhood of $0$ along the positive real ray and a sector around it. The common exponent $t^{d+1}$ separates Taylor degrees. Within each degree the other exponents [distinguish monomials](ZilberPink/QCRates.lean). An analytic relation on the arc therefore [vanishes on the chart](ZilberPink/QCDense.lean). Adjoining time and the exponential coordinates gives a [rational differential equation](ZilberPink/QCExtended.lean). This implements the idea of §6.3 with a different arc and avoids a separate lift of the image arc.

## Multiplicity and separation along a trajectory

Let $\gamma$ be a holomorphic curve germ $(\mathbb C,0)\to\mathbb C^n$ [solving a polynomial differential equation](ZilberPink/QTTrajectory.lean). [`Follows.multiplicityBound`](ZilberPink/QJTrajectory.lean) gives constants $C,a$ such that for **all** complex polynomials $P$ with $P\circ\gamma$ nonzero as a germ,

$$
\operatorname{ord}_0(P\circ\gamma)\le C(1+\deg P)^a.
$$

[The radical bound](ZilberPink/QKRadical.lean) puts $q^{(D+2)^{4^n}}$ in any ideal generated in degrees at most $D$ whenever $q$ belongs to its radical. Applying it to ideals of successive derivatives forces [strict increases of prime height](ZilberPink/QJDrop.lean) until a nonzero derivative occurs, with [polynomial growth in the degree](ZilberPink/QJCost.lean). This proves the estimate needed here. The sharper bound cited in §6.3 from Gabrielov, Theorem 2(i), is outside this result. For affine-linear fields, [`Follows.order_affine_lt`](ZilberPink/QTAffineField.lean) gives the strict upper bound $(1+\deg P)^n$.

For separation, assume the starting point and the field coefficients are algebraic. Let $u$ be a coordinate projection of $\gamma$.

1. [`Follows.taylor_lower`](ZilberPink/QTCoefficient.lean) gives, for each natural $b$, some $c\ge b$ such that for all sufficiently large $M$, every test $p$ and every $v\le M^b$, each nonzero coefficient $(p\circ u)^{(v)}(0)/v!$ has magnitude at least $2^{-M^c}$. This uses the differentiation argument of §6.3, with [common denominators and bounds on conjugates](ZilberPink/QTIterate.lean).
2. Suppose $u$ lies locally in $S$ and every algebraic polynomial relation on its germ vanishes on $S$. [`Follows.testJetBound`](ZilberPink/QTOrder.lean) and the multiplicity bound control the first nonzero Taylor coefficient. [`exists_on_arc`](ZilberPink/QPArc.lean) finds a single parameter for all sufficiently large scales by Cauchy's inequality, [divided differences](ZilberPink/QPDivided.lean) and [Borel–Cantelli](ZilberPink/QPDisks.lean).
3. If $u$ also lies locally in $T$, [`Follows.closure_separatedOn_of_dense`](ZilberPink/QJTrajectory.lean) puts $u(0)$ in the ordinary closure of points in $T$ separated on $S$. `FollowsRational.closure_separatedOn_of_dense` allows a common denominator nonzero at the initial point.

## Scope

The leaf theorem supplies the dense trajectory, its multiplicity bound and the separated parameter. Applying it to the Hodge locus in [§§6.2–6.3](../main.tex) still requires the leaf chart, the regular tangent and image data, the algebraic starting presentation and the identification of the image germ's algebraic closure with the desired parameter space. The theorem does not construct those presentations or transport the arithmetic fundamental group action.
