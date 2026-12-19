# Quantitatively separated parameters

Lean proves existence in every open coordinate polydisk. For the leaf images in [§6.3 of the manuscript](../main.tex), it proves existence **given a suitable trajectory and a polynomial bound on vanishing orders**. The namespace is `ZilberPink.Separation`.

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

## Projected trajectories

Let $\gamma$ be a holomorphic curve germ $(\mathbb C,0)\to\mathbb C^n$, starting at an algebraic point and [solving a polynomial differential equation](ZilberPink/QTTrajectory.lean) over the algebraic numbers. Let $u$ be a coordinate projection of $\gamma$.

1. [`Follows.taylor_lower`](ZilberPink/QTCoefficient.lean) gives, for each natural $b$, some $c\ge b$ such that for all sufficiently large $M$, every test $p$ and every $v\le M^b$, each nonzero coefficient $(p\circ u)^{(v)}(0)/v!$ has magnitude at least $2^{-M^c}$. This follows the differentiation argument of §6.3 using [common denominators and bounds on all conjugates](ZilberPink/QTIterate.lean). The proof gives a polynomial exponent without the sharper rate in the manuscript.
2. [`Follows.testJetBound`](ZilberPink/QTOrder.lean) uses a bound $M^b$ on the order of every test nonzero somewhere on $S$. [`exists_on_arc`](ZilberPink/QPArc.lean) then finds one parameter for all sufficiently large scales, after shrinking the germ to a disk. Its proof uses Cauchy's inequality, [divided differences](ZilberPink/QPDivided.lean) and [Borel–Cantelli](ZilberPink/QPDisks.lean).
3. If $u$ lies locally in $S$ and in a prescribed leaf image $T$, [`Follows.closure_separatedOn`](ZilberPink/QTLocalArc.lean) puts $u(0)$ in the ordinary closure of the points in $T$ separated on $S$. [`FollowsRational.closure_separatedOn`](ZilberPink/QTRationalArc.lean) allows a common denominator nonzero at the initial point.

## What remains for §6.3?

The polynomial and rational closure theorems above assume [`GermDense` and `MultiplicityBound`](ZilberPink/QTOrder.lean). Every polynomial over the algebraic numbers vanishing along the projected germ must vanish on $S$. There must be constants $C,a$ giving order at most $C(1+\deg P)^a$ for every complex polynomial $P$ with nonzero restriction to $\gamma$.

Here $S$ represents the manuscript’s $T(\mathbb C)$ in affine coordinates. The general leaf construction in [§§6.2–6.3](../main.tex), including the trajectory, its containment in the leaf and its density, remains open in Lean. So does the nonlinear multiplicity estimate attributed there to Gabrielov, Theorem 2(i). For affine-linear fields, [`Follows.order_affine_lt`](ZilberPink/QTAffineField.lean) proves the strict bound $(1+\deg P)^n$, discharging the multiplicity hypothesis in `Follows.closure_separatedOn_affine`.
