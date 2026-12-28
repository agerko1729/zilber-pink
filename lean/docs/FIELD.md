# Detecting a drop in Hodge orbit dimension at one point

[Descent from one point](ENVELOPES.md#contraction-and-descent) strengthens the optimum criterion below. If an optimum in an arithmetic input fails to descend, **every point** on it must fail the short projector test in every supplied arithmetic chart.

**Proved locally.** Given an arithmetic chart at $x$, a single rational projector detects whether the Hodge orbit dimension at $x$ is smaller than on its arithmetic envelope. For a variation of rank $r$, only mixed partials of total order **strictly below $r^4$** are needed.

**Open globally.** This bound controls the order of differentiation. It gives no bound on the projector’s denominator, the degree of a polynomial relation or the number of exceptional points. See [the exact remaining estimates](#return-to-zilberpink).

## Which germ and which projector?

Work on a smooth model $B$ stable under $\operatorname{Aut}(\mathbb C/\overline{\mathbb Q})$. Let $E_x$ be the smallest closed subvariety defined over $\overline{\mathbb Q}$ containing $x$. Write $a(Y)$ for the generic Hodge orbit dimension on $Y$ and $a(x)$ for the orbit dimension at $x$.

The [projector $T_x$](../ZilberPink/BKUFieldProjector.lean) is the orthogonal projection in $\operatorname{End}(V_x)$ onto the point Mumford–Tate Lie algebra, for the form induced by the polarization. Its matrix, packed as a vector in $\operatorname{End}(\operatorname{End}(V_x))$, is rational and of type $(0,0)$. On any irreducible $Y$ through $x$, its flat continuation has type $(0,0)$ near $x$ on $Y$ exactly when $a(Y)=a(x)$.

There are two chart questions.

1. [Lean constructs parameters for the entire germ of $E_x$](../ZilberPink/BKUFieldPlotProjection.lean) in any given ambient immersed plot through $x$. Let $w(t)$ denote the base coordinates in these parameters, with $w(0)=w_0$.
2. The variation must have an [arithmetic patch](PATCHES.md). In de Rham coordinates the Hodge flag frame and the coefficients of the connection are regular expressions over $\overline{\mathbb Q}$ in the base coordinates. The Betti-to-de Rham comparison matrix itself need only be analytic. The project does not construct such patches for arbitrary inputs.

Write $y(t)$ for the flat continuation of $T_x$ in de Rham coordinates. Express $y(t)$ in the flag frame, and retain just the components with negative filtration labels. The [point criterion](../ZilberPink/BKUFieldRank.lean) is

$$
a(x)=a(E_x)
\quad\Longleftrightarrow\quad
\partial^\nu(\text{each retained component})(0)=0
\quad\text{for all }|\nu|<r^4.
$$

It uses reality and weight zero on the double endomorphism system. All derivatives are taken **on $E_x$**. At an algebraic point $E_x=\{x\}$, so the test cannot detect a drop relative to a larger input.

## Why the order is bounded

For a rank-$s$ system $\partial_i y=A_i y$ on this germ, a component has the form $b(t)y(t)$ with $b$ a regular arithmetic row. Each coordinate velocity of $w$ at the center extends to a [field derivation](../ZilberPink/BKUFieldEquation.lean) $\delta_i$ of $\mathbb C$ over $\overline{\mathbb Q}$. On a regular arithmetic expression, $\delta_i$ applied to its central value computes the analytic derivative at zero. Hence a differentiated row at the center is

$$
D_i b=\delta_i b + b A_i(0).
$$

Start with $b(0)$ and span the rows obtained by successive applications of the $D_i$. By the product rule, [one equality of consecutive spans forces stabilization](../ZilberPink/BKUFieldRows.lean). Orders below $s$ already span all orders, including when the starting row is zero. [Pairing with $y(0)$ and using analyticity](../ZilberPink/BKUFieldOrder.lean) proves the test. Here $s=r^4$. This argument relies on the center being generic over $\overline{\mathbb Q}$ in its **own** envelope.

More generally, allow a [rational Lie subalgebra containing the Hodge grading at $x$](../ZilberPink/BKUFieldCandidate.lean). Take its orthogonal projector and apply the same finite test. Among the candidates that pass, [the minimum filtered rank is exactly $a(E_x)$](../ZilberPink/BKUFieldMinimum.lean). Filtered rank is dimension modulo the intersection with the stabilizer of the flag. The minimum is attained. The theorem gives no finite search over candidates.

## A first-order obstruction

If $a(x)<a(E_x)$, some retained component of the point projector crosses zero after fewer than $r^4$ differentiations. More precisely, a derived arithmetic row pairs to zero at the center and the pairing has a nonzero first derivative there. Clearing denominators produces [one polynomial relation](../ZilberPink/BKUFieldFailure.lean) of the form

$$
p(w_0)y(0)=0,\qquad \partial_i\big(p(w(t))y(t)\big)(0)\ne 0,
\qquad p\in\overline{\mathbb Q}[w]^{1\times s}.
$$

There is also a witness with integer coefficients, possibly nonlinear in $y$. The converse claim that every such relation failure implies a Hodge orbit drop is **not** part of the theorem.

For any transported vector, the following conditions are equivalent.

- No polynomial row as above gives a first-order failure.
- [Every arithmetic linear relation persists as a germ](../ZilberPink/BKUFieldPersistence.lean). The neighborhood can depend on the row.
- For each base direction, let $v=\partial_i y(0)$ and $K=\overline{\mathbb Q}(w_0)$. For every row $b$ over $K$ with $b y(0)=0$, one has $b v+(\delta_i b)y(0)=0$.
- [There is an additive lift](../ZilberPink/BKUFieldRelationBound.lean) sending $y_j(0)$ to $v_j$ and satisfying $L(a z)=aL(z)+\delta_i(a)z$ for $a\in K$, $z\in\mathbb C$. The lift need not kill $1$ or be a field derivation.

A failure has a [quantitative consequence](../ZilberPink/BKUFieldSeparation.lean). For arbitrarily close conjugates $w(t)$ of $w_0$ there is separation

$$
\|y(t)-\alpha\sigma(y(0))\|>\eta\,\|w(t)-w_0\|
$$

for **every** $\sigma$ over $\overline{\mathbb Q}$ sending $w_0$ to $w(t)$ and **every** $\alpha\in\mathbb C$. The same $\eta>0$ works along these conjugates. It can depend on the point, chart and vector.

## Three different conjugacy conditions

| Condition | What it requires |
| --- | --- |
| [`FirstOrderMatch`](../ZilberPink/BKUFieldMatching.lean) | At each nearby base conjugate, **some** automorphism and scalar achieve error little-o of the base displacement. This excludes linear failure. |
| [`FirstOrderReal`](../ZilberPink/BKUFieldReal.lean) | For **all** nearby simultaneous conjugates of $(w_0,y(0))$, the imaginary part in the flat frame is little-o of the full tuple displacement. |
| [`AllConjugatesMatch`](../ZilberPink/BKUFieldPositiveMatch.lean) | At each nearby base conjugate, **every** automorphism over it matches $y(t)$ exactly, with scalar one. The conjugated column need not be nearby in the hypothesis. |

For a real initial flat vector, the second condition gives [exact return for nearby simultaneous conjugates](../ZilberPink/BKUFieldRigidity.lean) and [an exact choice over each nearby base conjugate](../ZilberPink/BKUFieldExact.lean). It is equivalent to [algebraicity of the entries over $K$ and tangency of all horizontal velocities to all arithmetic relations of the joint tuple](../ZilberPink/BKUFieldCharacter.lean). At an algebraic base point the [first test is automatic and the second means the column has algebraic entries](../ZilberPink/BKUFieldSingleton.lean).

The third condition is equivalent to [arithmetic regularity of the column on the germ](../ZilberPink/BKUFieldPositiveRegular.lean). For a Lie projector it is equivalent to [membership of the central entries in $K$ and absence of linear failure](../ZilberPink/BKUFieldTraceMatch.lean). The trace of a nonzero projector is a positive integer and supplies a [normalization](../ZilberPink/BKUFieldTrace.lean). Rationality in the Betti marking alone does not supply membership in $K$ in the de Rham frame.

## Scope and examples

[All special subvarieties of the base are defined over $\overline{\mathbb Q}$](../ZilberPink/BKUFieldSpecials.lean) if and only if $a(x)=a(E_x)$ for every $x$. For a finite sum of the same weight it suffices to check all pairs, including repetitions. [With patches everywhere](../ZilberPink/BKUFieldDescent.lean) this is equivalent to passing the finite test at every point.

An [optimal subvariety on an arithmetic closed input](../ZilberPink/BKUFieldOptimum.lean) that is not defined over $\overline{\mathbb Q}$ contains a point with the same envelope and generic orbit rank as that subvariety. There the orbit dimension rises by at least two on the envelope, and the projector fails in every supplied patch. In the [rank-twelve example with fixed factors](../ZilberPink/BKUFieldOptimumFrozen.lean) patches exist, the rank rises from two to four and there are finitely many complex optima on each closed input.

On a line with algebraic punctures [patches exist for finite sums of the same weight with summand ranks at most three](../ZilberPink/BKUFieldLineSum.lean). At a transcendental parameter of a rank-two variation with positive period dimension [the projector is constant in every patch](../ZilberPink/BKUFieldPositiveLine.lean). At a transcendental parameter, [one patch gives exact matching for all projections](../ZilberPink/BKUFieldPositiveMoving.lean) in weight-zero rank three of positive period dimension or for moving adjoints with rational three-dimensional simple ideals. The patch may depend on the point and ambient plot. See also [commensurable monodromy](../ZilberPink/BKUFieldPositiveIndex.lean). In general, on this line with full Lie monodromy and an arithmetic connection, existence of such a patch at a transcendental parameter is **equivalent to maximal orbit rank**.

## Projectors at arbitrary centers

Let $A=\{p\ne0\}\subset\mathbb C^d$ with $p$ a nonzero polynomial over $\overline{\mathbb Q}$. Take **any complex point** $x$ of $A$. The [projector theorems](../ZilberPink/Recenter/Projectors.lean) have these two scopes.

| Theorem | System whose projector is transported |
| --- | --- |
| `regular_projector_sum` | A finite direct sum of weight-zero integral variations of rank three, each with positive period dimension on $A$. There is no independence assumption. |
| `regular_projector_of_invariant_ideals` | The moving adjoint of an integral variation. Each complex simple ideal of the monodromy Lie algebra must be three-dimensional, defined over the rationals and preserved individually by loops. In `regular_projector_adjoint`, neatness or generation by unipotents of the moving monodromy suffices for loop invariance. |

For every ambient immersed plot centered at $x$, there is one centered arithmetic patch that works for **every** field projection of $E_x$. Pull back the fixed flat projector $T_x$ to that germ and write it in the patch. Each entry is locally a quotient of polynomials over $\overline{\mathbb Q}$ in the chart coordinates, with denominator nonzero at the center. In particular, the entries there lie in $\overline{\mathbb Q}(x)$. At algebraic points they are algebraic. The statement applies even when $a(x)<a(A)$ or the period differential vanishes.

This is regularity on $E_x$. It gives no bound on degrees or heights and no claim that the projector of each nearby fiber equals the transported $T_x$. For the adjoint in `regular_projector_adjoint` at maximal orbit dimension, [a stronger assertion](../ZilberPink/Recenter/Frames.lean) gives a patch in which this transported projector is constant on the ambient plot.

### An orbit drop on the Legendre square

Pull back the moving adjoint of the Legendre family along the two projections from $(\mathbb C\setminus\{0,1\})^2$ and take their direct sum. The [example](../ZilberPink/Recenter/LegendreSquare.lean) gives generic orbit dimension two and orbit dimension at most one on the diagonal. `exists_diagonal` gives a diagonal point with orbit dimension one and positive-dimensional arithmetic envelope. At this point, `regular_projector` controls the transported projector along a germ of positive dimension. No atypicality claim is needed for this example.

### How the rational comparison is recovered

1. Choose a ray on which the period varies. Let $k$ be the degree of the first nonconstant Taylor term of the local parameter. The [Padé frame of order $k$](../ZilberPink/Recenter/Pade.lean) gives a [projective connection](../ZilberPink/Recenter/Connection.lean). Its arithmeticity uses [comparison of jets](SECTIONS.md#comparing-the-jets-at-different-points). The conic in rank three admits a local symmetric-square frame. [Local patches](../ZilberPink/Recenter/Frames.lean) exist in ranks up to three in any pure weight, and for sums of one pure weight whose moving summands have rank at most three. Stationary summands can have arbitrary rank. Projector regularity above has stronger hypotheses.
2. Compare two moving ternary summands using independent arcs. [Ramification](../ZilberPink/Recenter/Ramification.lean) matches their highest lines even at critical points. In the patch the [derivatives match at nearby conjugate centers](../ZilberPink/Recenter/Adjacent.lean). [Arithmeticity of the special subvarieties of $A\times A$](../ZilberPink/Recenter/Correspondences.lean) forces a rational match on the conjugated germ. A moving line spans the plane of the conic, so the [projective comparison](../ZilberPink/Recenter/Comparisons.lean) is unique along that germ.
3. On the conjugacy orbit, the marked point groups are locally constant. At point orbit dimension one, [uniqueness up to scalar](../ZilberPink/Recenter/Points.lean) identifies the returned rational match. At dimension zero a rational rotation and its algebraic eigenvalues force the comparison to act trivially on the point Lie algebra. The [joint argument](../ZilberPink/Recenter/Joint.lean) therefore preserves arbitrary relations between the dimension-zero components.
4. Normalization of the point Lie algebra gives [exact matching](../ZilberPink/BKUFieldPositiveNormalizer.lean) of the trace-orthogonal projector. The [regularity criterion](../ZilberPink/BKUFieldPositiveRegular.lean) gives the local rational expressions.

The proof uses the library's earlier arithmeticity of special subvarieties for [moving sums](../ZilberPink/SpinSweepPrincipal.lean) and the separate [product result](../ZilberPink/BKUReturnProduct.lean). [Arithmeticity for moving adjoints](../ZilberPink/SpinArithPrincipal.lean) even allows permutations of the ideals. Projector regularity here uses the individual invariance stated in the table.

## Return to Zilber–Pink

[The exact reduction on rational bases](../ZilberPink/BKUFieldExceptions.lean) reads

```lean
BKU.rational_iff_exceptions (hf : PointExcess.SmallOnRays f) :
  RationalPointTest ↔ PairProjector.ArithmeticEstimate ∧ BKU.ExceptionalDenominators f
```

The first estimate tests [algebraic points on lists of rationally irreducible moving systems](FACTORS.md). The second uses a [finite family of moving representatives](../ZilberPink/RationalPowerRepresentatives.lean) for each rational principal open $B$ of dimension $d$ and rank $r$. For a representative and an irreducible closed complex input $Y$, test nonalgebraic points $x\in Y$ only when both

$$
a(Y)-a(x)>\dim Y+ f(d+r),\qquad
a(B)-a(x)>c_x,\qquad c_x=\dim E_x+f(d+r).
$$

One of two alternatives must hold.

1. [A candidate of filtered rank at most $a(x)+c_x$ passes the linear relation test](../ZilberPink/BKUFieldAllowance.lean). The comparison may instead use a point lifting $x$ on another smooth stable base. In that case an equivariant regular map and a local Hodge representation of the pullback are required. The allowance $c_x$ stays fixed and is added to the auxiliary system’s point rank. Either test implies $a(E_x)\le a(x)+c_x$.
2. [A rational Lie projector certifies rank strictly below $a(Y)$](../ZilberPink/GradingProjectorBound.lean). One denominator bound for the original representative and $Y$ must work at all points needing this alternative. It needs no chart.

At points with $a(E_x)-a(x)>c_x$, the first alternative is impossible. If they also meet the loss threshold on $Y$, the second alternative must cover **all** of them. Pointwise existence of a denominator is automatic. Uniformity prevents these points from being Zariski dense in $Y$. The [argument on powers](../ZilberPink/OwnEnvelopeComparison.lean) works with $f=0$, any fixed nonnegative constant, or the integer square root, among [other choices](../ZilberPink/PointExcessThreshold.lean). [A stronger sufficient hypothesis](../ZilberPink/BKUFieldRoute.lean) demands the first alternative at every nonalgebraic point satisfying the loss threshold on $B$, regardless of $Y$.

**Neither uniform estimate has a general Lean proof.** Passage from rational bases to the conjecture in this route also requires [integral conjugate traces or suitable realizations](../THEOREM.md). The [direct equivalence over complex bases](../THEOREM.md#uniform-projector-bounds-for-pairs) has one open estimate and requires neither comparison hypothesis.

## Relation to earlier work

[Saito and Schnell](https://arxiv.org/abs/1408.2488) give a field-of-definition criterion involving a rational point. [Klingler, Otwinowska and Urbanik](https://arxiv.org/abs/2010.03359) study fields of definition and conjugacy of special subvarieties. [Urbanik, §1.1 and §2](https://arxiv.org/pdf/2106.09342#page=4) develops jets of local period maps. The criterion here is about the field of definition of subsets of the base. It does not prove that conjugates remain special or that Hodge classes are absolute.

The [period-relation preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L267-L301) treats persistence under arithmetic group translates. Its [polydisk argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L699-L806) motivates separating bounds on derivatives from arithmetic estimates. No theorem of that preprint is assumed here. The finite-order argument uses the linear differential equation on the point’s own arithmetic envelope. See [the manuscript audit](../../REVIEW.md) for the scope of the other comparison inputs.
