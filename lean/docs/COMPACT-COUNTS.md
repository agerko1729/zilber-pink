# Counting optimal subvarieties on compact sets

[Statement of Zilber–Pink](../THEOREM.md) · [Period graphs](PERIOD-GRAPHS.md) · [André–Oort](ANDRE-OORT.md) · [Inspect the Lean statements](../CheckBKU.lean)

The [global count](GLOBAL-COUNTS.md) removes the compact-set restriction for full Lie projectors. This guide explains the separate compact proof and its uniformity in auxiliary algebraic families.

For Legendre powers the [estimates in translated period charts](MODULAR-ORBITS.md) treat points approaching the cusps and give finiteness for optimal points with all coordinates in prescribed elliptic isogeny classes or CM.

## The estimate

Fix a polarizable integral variation $V$ of pure Hodge structure on a smooth irreducible complex quasi-projective base $B$. Write $a(Z)$ for the generic Hodge orbit dimension on an irreducible closed subvariety $Z$. Put $e(Z)=a(Z)-\dim Z$. In a fixed irreducible closed input $Y$, a member $Z\subseteq Y$ is **optimal** if $e(Z)<e(W)$ for every irreducible closed $W$ with $Z\subsetneq W\subseteq Y$.

Let $K\subseteq B$ be compact in the classical topology. Take $D(Z)$ to be the [least common denominator](../ZilberPink/RationalAdvanceMax.lean) of the polarization-orthogonal projector onto the full Hodge Lie algebra at a point of maximal group dimension on $Z$. Then for every $\varepsilon>0$ there is $C>0$ such that for every $H\ge1$,

$$
\#\{Z\text{ optimal in }Y: Z\cap K\ne\varnothing,\ D(Z)\le H\}
\le C H^\varepsilon .
$$

[Meeting.lean](../ZilberPink/CompactCounts/Meeting.lean) proves finiteness at each cutoff and the displayed inequality. The input can also be reducible. The constant can depend on $V,Y,K,\varepsilon$. The compact set can meet several markings. There is no restriction on the field of definition or the stationary part.

| Declaration | Family counted |
|---|---|
| `compact_optimal_count` | Distinct optimal points of $Y$ in $K$ |
| `compact_meeting_optima_closed` | Optimal subvarieties of any closed input meeting $K$ |
| `compact_meeting_maximal_atypical` | Maximal members of the full BKU atypical family meeting $K$ |

The last result assumes a domain level containing monodromy and a proper period map at that level. It includes members whose entire period image lies in the singular locus. On a projective base one may take $K=B$. The estimate alone gives no uniform upper bound on the denominators.

### Why meeting the compact set suffices

The [earlier containment argument](../ZilberPink/CompactCounts/Counting.lean) uses finitely many algebraic cuts that assign distinct optimal points to members, preserving their denominators. A member meeting $K$ can have its assigned point outside $K$. Also, a special point of intersection can have a different denominator from the generic one.

Take an ultrafilter on the members. Compactness gives a limit of chosen intersection points. [Nearby general samples](../ZilberPink/CompactCounts/Samples.lean) select one bounded projector per member along the filters. The [Weierstrass equations](../ZilberPink/CompactCounts/Sheets.lean), the incidence dimension bound and optimality force a sheet of dimension $\dim Z$ with germ in the member. Monic equations give nonempty fibers over a common open set of projection values, with witnesses in a possibly different compact set. A [generic cut](../ZilberPink/CompactCounts/Projection.lean) gives distinct optimal points of unchanged denominator. The point bound applies there. A finite cover completes the count.

`SubpowerCount.intrinsic` and `SubpowerCount.discriminant` allow cutoffs on [intrinsic tensor height or trace discriminant](ORDERS.md). The order consists of integral Hodge endomorphisms of the **endomorphism lattice** of $V$. The trace is in this representation. Polynomial comparisons preserve the estimate after decreasing the exponent. These counts have no degree weights.

## Uniform finiteness in one marking

In `uniform_curve_count` take $K$ in one marking and fix $b\in\mathbb N$. Choose any set of matrices for which **each pair of entries** satisfies a common nonzero polynomial relation of total degree at most $b$. The polynomial may depend on the pair and the set. The number of optimal points in $K$ with full Lie projector in that set has a bound independent of all the complex coefficients. There is no denominator cutoff. The [fixed-family results](PERIOD-GRAPHS.md#what-this-gives-for-exceptional-points) also allow certain auxiliary idempotents.

## Why dimension gives a count

1. **Incidence.** In a flat marking, the full Lie projector preserves the parabolic subspace of endomorphisms stabilizing the Hodge flag. This is a [closed condition](../ZilberPink/CompactCounts/Incidence.lean) on the matrix and the flag. At an optimal point, the [tangent estimate](../ZilberPink/CompactCounts/Tangent.lean) bounds the flag directions allowed by a fixed matrix. Combine this with the [local period-graph inequality](PERIOD-GRAPHS.md). For an immersed germ of incident base–matrix pairs through the point and its full projector, either the base is constant or the germ dimension $d$ is strictly less than the algebraic dimension bound $q$ on the matrix coordinates. The [germ theorem](../ZilberPink/CompactCounts/Markings.lean) needs the full projector only at the center.
2. **Analytic families.** Encode polynomial relations by bounded coefficient vectors. A limiting equation can vanish on an entire fiber. [Finite generation by Taylor coefficients](../ZilberPink/CompactCounts/Generation.lean) allows [normalization before Weierstrass preparation](../ZilberPink/CompactCounts/Preparation.lean). Along an ultrafilter of samples approaching a limit, [analytic sections](../ZilberPink/CompactCounts/Parametrization.lean) pass through the samples. Each has a left inverse in $d$ free coordinates. A fixed finite list of continuous weights gives expansions of analytic observables with analytic coefficients in the free coordinates and extra parameters. These parameters depend only on the original fiber. Individual sections need only exist as germs.
3. **Count each fiber.** If $d=0$ or $d\ge q$, the projected sections are locally constant. A [Vandermonde argument](../ZilberPink/CompactCounts/Vertical.lean) bounds the number of different values. For $0<d<q$, [Taylor approximation and an integer determinant](../ZilberPink/CompactCounts/Interpolation.lean) give polynomial relations on at most $H^{4q+4}$ pieces. On each piece the dimension bound falls to $q-1$. The degree of the new relations can grow with $m$ when the cutoff for the rational coordinates is $H^m$. The power of $H$ in the number of pieces is independent of $m$.
4. **Conclude.** The [induction](../ZilberPink/CompactCounts/Cuts.lean) is uniform in the polynomial coefficients and in additional fixed complex parameters. Start at $q=r^4$ for a rank-$r$ variation, when no equations are required. On a compact part of a marking the [norm bound](../ZilberPink/PeriodBounds/Surfaces.lean) controls numerators in terms of the denominator. Compactness gives a finite cover. Taking $m$ large gives every positive counting exponent.

## Bounded Weil height on complex bases

For a finite sum of integral elliptic variations on $B$, [`finite_elliptic_optimal_bounded_height`](../ZilberPink/CompactCounts/WeilHeight.lean) proves finiteness of optimal points of $Y$ whose **base coordinates** represent an algebraic projective point of bounded absolute logarithmic Weil height. There is no degree or compactness restriction. The equations of $B$ and $Y$ may have transcendental coefficients. Even the modular invariants of the selected points may be transcendental.

[`finite_optimal_bounded_invariants`](../ZilberPink/CompactCounts/Invariants.lean) instead imposes bounded logarithmic height and algebraicity on **each modular invariant**. The base coordinates may be transcendental. It suffices to have elliptic period charts giving the point orbit rank as the number of non-CM isogeny classes. The input may be reducible. The same test throughout a member gives finiteness of optima and, with the level and properness assumptions, of maximal atypical members. The [CM case](ANDRE-OORT.md) needs neither height cutoff.

Here is the proof for base coordinates. Write $d$ for the degree of the field generated by their ratios in a valid chart.

1. For any fixed height bound and finite set of complex constants, [`compact_packet_complex`](../ZilberPink/CompactCounts/Conjugates.lean) puts at least $\delta d$ distinct conjugates in one compact subset of $B$, for a uniform $\delta>0$. The conjugating automorphisms fix the constants. The compact set and $\delta$ may depend on the height bound.
2. A complex polynomial cutting out the boundary may take transcendental values. Use a [matrix of rational monomials](../ZilberPink/CompactCounts/OrbitSpan.lean) on conjugate rows. The coefficients expressing dependent columns are fixed by the stabilizer of the constants. They are algebraic of bounded degree and, by Cramer's rule, of bounded height. Thus only finitely many coefficient matrices occur. Invert a nonzero minor and control all the entries on a positive fraction of the joint conjugates. On each compact set so obtained at least one row stays away from the boundary polynomial's zero set. Choose a row maximizing the absolute value. Pass from a positive fraction of the tuples to a positive fraction of the conjugates of one coordinate row using [equal fiber sizes on full orbits](../ZilberPink/CompactCounts/Embeddings.lean).
3. Fixing finitely many coefficients of the base, input and modular graphs [preserves optimality](../ZilberPink/CompactCounts/Elliptic.lean). The full Lie denominator at these conjugates is polynomially bounded in $d$. For algebraic invariant values this uses the [CM discriminant and elliptic match estimates](ELLIPTIC.md). For a related pair with a transcendental invariant, [bounded-degree equations for the arithmetic orbit](../ZilberPink/ComparisonOrbitGraph.lean) give a [uniform index bound](../ZilberPink/ComparisonOrbitIndex.lean).
4. The compact estimate, with the degree as cutoff, gives $\delta d\le C\sqrt d$. Thus the degree is bounded. Finiteness for bounded degree and height finishes the argument. For the invariant-height test, lift to Legendre parameters and apply the base-coordinate theorem on their product. Induction on the exceptional sets of the projections handles fibers of positive dimension.

[`finite_ternary_optimal_bounded_height`](../ZilberPink/CompactCounts/WeilHeight.lean) gives base-height finiteness on a principal affine open defined over the algebraic numbers. It requires [individually rational three-dimensional moving ideals](TERNARY.md) and one of rational isotropy, unipotent generation or neatness as specified in the statement. Finitely many frozen algebraic fibers of the moving system account for the stationary part.

## Earlier work and scope

- For the analytic method see [Binyamini–Novikov, Theorems 2–3 and Proposition 7](https://arxiv.org/pdf/1605.04537#page=8) on uniform Weierstrass decomposition and interpolation, and [Habegger–Pila, Corollary 7.2](https://arxiv.org/pdf/1409.0771#page=23) on counting distinct projections with bounded-height witnesses.
- [Urbanik, Theorem 1.10](https://arxiv.org/pdf/2512.04491#page=4) gives a global degree-weighted estimate for a class of isolated period-zero atypical members under rational simplicity of the generic adjoint group. His cutoff bounds tensors defining atypical domains. For conjugates away from an arithmetic boundary see [Binyamini–Schmidt–Yafaev, Lemma 9](https://arxiv.org/pdf/2104.05842#page=8).
- For modular and Shimura inputs see [Habegger–Pila, Theorem 10.1](https://arxiv.org/pdf/1409.0771#page=38), [Baldi–Binyamini–Daw–Urbanik, Remark 6.4](https://arxiv.org/pdf/2612.07478#page=29) and the stronger claims of the [OpenAI preprint on effective Zilber–Pink, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf). The Lean arguments here use none of those results as assumptions.

A count growing more slowly than every positive power of $H$ can still tend to infinity. The [uniform discriminant estimate for general isolated points](ORDERS.md#the-missing-arithmetic-bound) is open in Lean.
