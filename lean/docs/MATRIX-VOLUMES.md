# Volumes of arithmetic row matrices

[Appendix A of the manuscript](../../main.tex) compares the same matrix at two embeddings. Start with the **unscored** arithmetic matrix. The two real score lists must agree, but need not be algebraic.

Lean proves the mean estimate in A.1, simultaneous selection of samples for prescribed row tests in A.2, and [comparison of true midpoint distances](#recovering-distances) in A.3 under endpoint bounds. For four labels on a common register these follow from [layout and gate estimates](#deriving-the-tail-bound-from-the-layout). **The construction of the sampling law assumes a [minimal modular plane](ADELIC-SPECTRUM.md#one-comparison-on-four-legs).** The field for the joint law is totally complex. The rational normalization of the finite places gives the required [weights above 2](LOCAL-PRICES.md#the-bridge-inequality). The conditional matrix theorems leave the [Hodge comparison](TRACE.md#remaining-arithmetic-estimates) open.

## Where to start

| Question | Lean declaration |
| --- | --- |
| How large is the mean error for one matrix? | [AllBridges.matrix_mean](../ZilberPink/Spectrum/Volumes/Mean.lean) |
| When is the hub limit finite? | [Evaluation.hubLog_finite_iff](../ZilberPink/Spectrum/Volumes/Rank.lean) |
| What happens under a change of row basis? | [Evaluation.hubLog_determinant](../ZilberPink/Spectrum/Volumes/Determinant.lean) |
| Do both embeddings use the same scalar correction? | [MatrixRun.original_limit and original_difference](../ZilberPink/Spectrum/Volumes/Correction.lean) |
| Which numerical bounds are needed? | [ScoredMatrix.Controls and MatrixRun.eventually_estimate](../ZilberPink/Spectrum/Volumes/Experiment.lean) |
| Which registers satisfy the bounds? | [Cloud.scored_controls](../ZilberPink/ArithmeticJets/PaddedRows.lean) |
| What is chosen before sampling? | [MatrixRun.fromPackets, estimates and select](../ZilberPink/Spectrum/Volumes/Selection.lean) |
| When do the sampled midpoint distances agree? | [Runs.distances](../ZilberPink/Spectrum/Heat/Comparison.lean) |
| How do ideal gates bound the actual distance from below? | [Layout.marked_lower](../ZilberPink/Spectrum/Origin/Dyadic.lean) |

Run the following commands from [the Lean project](../README.md).

```sh
lake build ZilberPink.Spectrum.Presentations.Growth ZilberPink.Spectrum.Heat.Comparison
lake build ZilberPink.Spectrum.Origin.Dyadic
lake lean CheckBKU.lean -- -DwarningAsError=true
```

## Mean absolute error of a constant matrix test

[The manuscript, Appendix A.1](../../main.tex) uses [OpenAI, *Adelic comparison for tensors and Hodge filtrations*, §§A10, B1 and H9b](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex). **Given a minimal modular plane**, [Adelic.AllBridges.matrix_mean](../ZilberPink/Spectrum/Volumes/Mean.lean) proves this estimate for a constant matrix over a totally complex number field with rational place normalization.

Assume $q$ blocks of $d$ rows with distinct identity pivot columns. The cloud has $s$ ordinary factors whose dimensions multiply to $d$, and a synchronized flag with $l$ choices at each factor. Put $c_f=\log q+s\log l$. Only the unscored matrix must be arithmetic. Fix real scores at the column flags and $\tau>0$. Subtract $(h+\tau/2)\log(qd)$ from the local log price of the scored matrix at hub distance $h$. As $h\to\infty$ this normalized price converges pointwise to $V$. There is a real center $E$ independent of the place and the sampled functional. For every $g>0$,
$$
\mathbb E_\infty |V-E|
\le 2\tau\bar b+\tfrac12\tau\log q+2g c_f+
                   (\log 2)\tau^2\log d/(2g).
$$
The expectation samples all infinite places and their local functionals. The budget $\bar b$ includes finite places.

* [Matrix powers](../ZilberPink/ThermalMatrices.lean) split by flag counts. Scoring each column by a real exponential scales each sector by one scalar. [Local projection and exponential addition](../ZilberPink/ThermalLocal.lean) bound the error from taking a maximum. [Pigeonhole counting](../ZilberPink/ThermalPivots.lean) supplies a pivot sector with the required entropy. Lean uses the [supremum over all positive powers and nonzero sectors](../ZilberPink/ThermalSpectrum.lean) at each hub, then the infimum over hubs. This proves the existence of a common center. For geometric prices of a [placed constant matrix](ADELIC-SPECTRUM.md#geometric-costs-of-matrix-sectors), the suprema at fixed lengths converge to this all-length supremum. The resulting center agrees with the manuscript’s limsup definition.
* The [Frobenius bound](../ZilberPink/ThermalFrobenius.lean) uses a squared operator norm estimate and the row count. The [one-bit operation](../ZilberPink/ThermalRecovery.lean) has squared norm $1/2$ and permits exact recovery with exchanged ports. The sign matrix has integral [Smith form and dyadic cost](../ZilberPink/ThermalBit.lean). [Lattice box matching](../ZilberPink/ThermalBox.lean) and [padding](../ZilberPink/ThermalPadding.lean) give the densities of matched and unused bits for arbitrary positive dimensions. The [price inequalities](../ZilberPink/ThermalMeasured.lean) imply the [bridge estimate](../ZilberPink/ThermalChain.lean). Its $\tau\log(d)/2$ cancels the ordinary dimension term in the [mean shortfall](../ZilberPink/ThermalShortfall.lean). Fatou's lemma gives the [absolute mean and its integrability](../ZilberPink/ThermalVolume.lean).

[One law per positive $\tau$](../ZilberPink/Spectrum/Bridge/Statement.lean) works simultaneously for all matrices, scores and displacements. The [matrix cost bounds](../ZilberPink/Spectrum/Volumes/Local.lean) can always be chosen. They use the Euclidean operator norm at infinity and the largest absolute entry at finite places. [Hub movement and pivot extraction](../ZilberPink/Spectrum/Volumes/Pivots.lean) give the pointwise limit. The [bridge](LOCAL-PRICES.md#the-bridge-inequality) applies to the [unscored sectors](../ZilberPink/Spectrum/Volumes/Sectors.lean) with side dimension $d^p$ on the $p$th power.

## Undoing the row correction

For a nonzero tensor $X$ on a fixed cloud, group the column legs and denote the matrix rank by $r$. With $m$ rows at the hub, the normalized log price differs from $(a+\tau/2)\log(r/m)$ by a bounded amount as the horizontal hub coordinate $a$ grows. The proof [compares the two-leg tensor with a diagonal of size $r$](../ZilberPink/Spectrum/Volumes/Rank.lean) using fixed linear maps in both directions. The finite limit $v(X)$ exists exactly when $r=m$. It is unchanged by a fixed vertical shift of the hub. The extended volume is $-\infty$ on the zero tensor and at a drop in row rank. In a fixed format it is upper semicontinuous and satisfies harmonic comparison along holomorphic disks.

For full row rank and invertible $G$ on the hub index,

$$
v(GX)=v(X)+\frac{\tau}{m}\log|\det G|.
$$

[OpenAI, *Adelic comparison*, §B1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2035-L2118) proves the determinant rule by subharmonicity and Liouville’s theorem. Here is the argument used in Lean.

1. The [inverse operator bound](../ZilberPink/Spectrum/Volumes/ChangeBasis.lean) and monotonicity give a finite limit after the change of basis. Multiply row $j$ by $\exp(a_j z)$ for real $a_j$. On a vertical line the price is constant by unitary invariance. Disk comparison gives convexity in $\operatorname{Re}z$ at each hub position. The limit preserves this convexity.
2. Move the cloud to the origin. [Two fixed linear maps](../ZilberPink/Spectrum/Volumes/Weighted.lean) recover this tensor from a weighted diagonal. Differentiating the diagonal’s log sum of exponentials at zero gives slope $\tau\sum_j a_j/m$ for its limiting volume. After subtracting the linear function with this slope, the original convex function is bounded above on the whole real line. It must be constant.
3. Remove diagonal phases. [Conjugate each elementary row addition](../ZilberPink/Spectrum/Volumes/Determinant.lean) by invertible diagonals until it approaches the identity. The diagonal corrections cancel, and the logarithmic operator cost tends to zero. The inverse addition gives the reverse bound. Mathlib’s induction by row operations proves the formula above.

For a rational scalar matrix $A$ with $q>0$ rows and invertible minor $A_\pi$, the endpoint operators must have determinant one. Then the [original scored volume](../ZilberPink/Spectrum/Volumes/Correction.lean) equals the pivot-normalized volume plus $\lambda\log|\det A_\pi|/q$ in replica units. This shift cancels in the difference of the two readings. At fixed replica it tends to zero as the cloud grows if the scalar matrix and pivot are fixed. No bound on the shifts for arbitrary varying minors is claimed. The [pivot construction](ARITHMETIC-JETS.md#from-programs-to-row-matrices) verifies the hypothesis of a finite limit here.

## Conditioning and order of limits

Write $B$ for the cloud size, $n$ for the replica count, $\tau=1/\sqrt B$ and $\lambda=\tau/\sqrt n$. At fixed outer parameter and $B$ use one stationary law at temperature $\tau$ for **all** matrices, scores, hub positions and $n$. The [dilation](../ZilberPink/Spectrum/Volumes/Gathering.lean) multiplies heights, scores, hub distances and bridge displacements by $\sqrt n$. Divide log prices and the center by $\sqrt n$. This gives the estimates at temperature $\lambda$ on the original sample space, with column multiplier $\exp(s_j/\lambda)$ for score $s_j$.

A packet is an event of probability at least $\delta>0$ in the joint space of places and evaluations. If an embedding of $K$ hits $i$, the event of **all** its extensions to a coefficient field $L$ has probability $2/[K:\mathbb Q]$. More generally let $S$ be a set of embeddings of $K$ sending the same element to $i$. For any field map $K\to L$, the [mass of the places extending $S$](../ZilberPink/Spectrum/Volumes/Selection.lean) is $2|S|/[K:\mathbb Q]$. Both packets use the same orientation and may overlap. At a chosen representative of a complex place, [transport the coefficients](../ZilberPink/Spectrum/Volumes/Packets.lean) by the identity or complex conjugation before evaluating. This fixes the real score multipliers.

The [padded register](../ZilberPink/ArithmeticJets/PaddedRows.lean) keeps the main digits, lower external digits and modes at height zero. Each active channel and its spectator belong to a specified external slot. A common coordinate numbering and the place bounds of the endpoint operators are required. The weighted arithmetic budget is an offset plus a term linear in mode length. At fixed program length, input heights and level, the slope is independent of the number of replicas and block dimension.

Let $R=k\sqrt r$ and take $g=\sqrt{M+r}$. In the [conditions on the test](../ZilberPink/Spectrum/Volumes/Experiment.lean), $\lambda^2\log d$ for the ordinary dimension $d$ is eventually bounded by a multiple of $M+r$. For dimensions at nonzero height, a multiple of $r$ suffices. Only the latter enter the quadratic cost of gathering the cloud. The resulting center is $O(R)$ **for the normalized matrix**.

Average before dividing by packet mass and the positive signal unit $R_0$ of the test, with $R\le C R_0$ for the test constant $C$. The sum of the two expected absolute errors divided by $R_0$ is bounded by a constant times

$$
\frac{\sqrt{M+r}}{\delta k\sqrt r}+\frac{\eta(1+H+M)}{\delta k}.
$$

Here $H$ bounds the height of the parameter. For each test the constant and the outer threshold work for all $n$. The lower threshold for $B$ can depend on $n$ and the outer parameter. The numerical estimate holds beyond this threshold wherever the controls hold. For a family the controls need only hold eventually along the inner ultrafilter. [MatrixRun.estimates](../ZilberPink/Spectrum/Volumes/Selection.lean) has this order of quantifiers. It requires the stated mode, height, score, flag and slope bounds.

When $(1+H+M)/(\delta k)\to0$, [simultaneous selection](../ZilberPink/ThermalSelection.lean) returns a single pair of samples for each outer parameter and cloud index. Along the inner ultrafilter both places stabilize and an initial list of tests has small errors at unbounded replica indices. Its length tends to infinity in the outer limit. Each chosen replica and each auxiliary event can have its own set of successful cloud indices in the inner ultrafilter. Taking copy number $2^j$ at index $j$ gives unbounded dyadic replica sizes. The proof also retains each of countably many auxiliary events **if** its probability tends to one at fixed outer parameter. It transfers the law to the range of the observed errors and event indicators and returns representatives in the original sample space.

## Recovering distances

The geometric construction follows [OpenAI, *Adelic comparison*, §§B1–B3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2035-L2656). [§B3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2355-L2369) explains the connection to Cornut's metric on filtrations and the Birkhoff–Dedekind theorem on two chains in a modular lattice.

A presentation specifies linear equations on copies of the input spaces and an output map. Together the rows must have full rank. The original volume subtracts the total log volume of the equation rows from that of all rows. Each term is its row count times its hub volume. With no equations the subtracted term is zero. [Scales.order_iff](../ZilberPink/Spectrum/Presentations/Families.lean) compares presentations by the normalized gain in original volume on taking their join. Identifying two presentations if both gains tend to zero gives a modular lattice. Individual normalized volumes can diverge. The proof works with [sequences modulo errors tending to zero](../ZilberPink/Spectrum/Presentations/Asymptotic.lean).

Fix an anchor $O$. Points between finite shifts of $O$ carry a metric whose square is the second moment of a relative probability law. The [completion is CAT(0)](../ZilberPink/Spectrum/Presentations/Segments.lean). To include an unbounded presentation $X$, clip it between $O[-r]$ and $O[r]$. A common integrable bound $f(t)$ on both directed gains against $O$ at thresholds $t\ge0$, with $f(t)\to 0$, gives
$$
d(X_r,X_s)^2\le 4\int_r^\infty f(t)\,dt \qquad (s\ge r\ge 0).
$$
Thus the clips define a [point of the completion](../ZilberPink/Spectrum/Presentations/Component.lean). A [shifted join gain](../ZilberPink/Spectrum/Presentations/Metric.lean) recovers the integral $\mathbb E(\xi-t)_+$ for the relative law of two such points. A [common change of output coordinates](../ZilberPink/Spectrum/Presentations/Actions.lean) preserves the law and the distance between true midpoints. Two determinant-one matrix operands on the same layout have [relative mean zero](../ZilberPink/Spectrum/Presentations/Centering.lean) if both belong to the component.

### Matrix actions at the origin

[Scales.origin_action](../ZilberPink/Spectrum/Origin/Action.lean) formalizes the [row action in §B3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2637-L2657). A [neutral reference](../ZilberPink/Spectrum/Origin/Wires.lean) has no equations, has orthonormal output rows and has a one-dimensional column factor at every nonzero height. Joining two copies gives even those trivial factors a binary tag. Charging for their movement costs a term tending to zero in the inner limit.

Let $R_0$ be the signal chosen for this experiment. With $n$ replicas the panel uses signal $R_*=\sqrt n\,R_0$, so $\tau/R_*=\lambda/R_0$. For an invertible matrix $g$, put equal mass on each $(\tau/R_*)\log\sigma_j(g)$, counting multiplicity. The [Gram determinant rule](../ZilberPink/Spectrum/Origin/GramVolume.lean) and a [uniform threshold estimate](../ZilberPink/Spectrum/Origin/SingularValues.lean) give the following conclusions if the empirical second moments are eventually bounded.

- The row action extends to a bijective isometry of the reference completion. The relative law at the reference is the weak limit of the empirical laws along the inner ultrafilter. The squared displacement is **at most** the upper limit of their second moments.
- If $\operatorname{rank}(g-I)/d\to0$, the isometry fixes every point. The proof uses [projection along the small perturbation space](../ZilberPink/Spectrum/Origin/SparseAction.lean).
- If just the empirical second moments tend to zero, the action fixes the reference. [Scales.packet_stable](../ZilberPink/Spectrum/Origin/Action.lean) proves this for gates and inverses satisfying the [short-path estimates](../ZilberPink/Spectrum/Origin/Operators.lean) at the packet representatives. This alone gives no pointwise identity away from the reference.

The sampled layout uses the same alphabets for every operand. An identity matrix on a heated factor of dimension greater than one therefore cannot serve as the neutral reference. [Enlarging the catalogue](../ZilberPink/Spectrum/Reference/Catalogue.lean) adds an identity wire of dimension $d$ at a site of height zero. Its factors at the other sites are one-dimensional. The original price of every tested system and every join of two systems is unchanged. All the [padded layouts](../ZilberPink/Spectrum/Reference/Places.lean) have such a site.

### Using the comparison

1. Choose the two segments of each experiment as [expressions](../ZilberPink/Spectrum/Presentations/Endpoints.lean) in a finite catalogue. Different catalogues may have different layouts and signal units. The [row queries](../ZilberPink/Spectrum/Presentations/RowQueries.lean) for all meshes and rational thresholds are fixed before sampling. Empty equation systems have weight zero.
2. [Runs.select](../ZilberPink/Spectrum/Presentations/Sampling.lean) uses the same samples, stabilized places and successful replica indices for all catalogues. [Experiments.growth](../ZilberPink/Spectrum/Presentations/Growth.lean) supplies the growth hypothesis. For each fixed query, one constant must work eventually in the outer index for **all** replica indices. The offsets and inner sets may depend on the replica. The bounds on heated dimensions and scores used to bound the common center can be dropped when taking the difference between the two readings. The layout size bounds and the hypotheses on the auxiliary events still apply. [Cloud.program_bounds](../ZilberPink/Spectrum/Presentations/ArithmeticBounds.lean) starts from `Program.Estimates` on a supplied alphabet and chooses one field and offsets before the operators.
3. For each place and outer index, bound both directed row readings from a reference to each of the four endpoints by the corresponding threshold tests of a law. Require uniformly vanishing quadratic tails for each family of bounding laws along the outer limit. [EndpointControl](../ZilberPink/Spectrum/Presentations/EndpointControl.lean) then constructs the four points and proves the tail condition for the two segments and the pair of their midpoints. No independent midpoint estimate is needed.
4. For fixed mesh, [agreement of row volumes](../ZilberPink/Spectrum/Presentations/Comparison.lean) compares the relative laws of the two approximations in both orientations at rational thresholds. The [displacement estimate](../ZilberPink/Spectrum/Presentations/Segments.lean) bounds the error to a true midpoint. Exhausting the meshes gives agreement of the true squared distances up to a term tending to zero, in signal units. If the padded squares are $v_i^2+c_i$ and $w_i^2+c_i$, [Compares.unpad](../ZilberPink/Spectrum/Presentations/Sampling.lean) gives $v_i^2-w_i^2\to0$. It assumes both identities. The correction need not converge.

### Four gates on a common product

There is a simpler alternative to step 3 for four fixed, unshifted labels of one layout. Undoing the matrix on any label gives the [same source point](../ZilberPink/Spectrum/Reference/Products.lean). At each selected place and outer index require the following.

- The source defines a point in the component of the extra wire. The laws to that point from the wire have uniformly vanishing quadratic tails in the outer limit.
- Each of the four matrices fixes the extra wire. [Layout.reference_stable](../ZilberPink/Spectrum/Reference/Places.lean) proves this from forward and inverse approximation estimates at the sampled places. Their common bound in the inner limit may depend on the outer index and replica.

At each place all four laws from the extra wire then equal the law from the wire to the source. Rebasing at the first endpoint puts the experiment in the tested catalogue and preserves the true midpoint distance. [Compares.gates](../ZilberPink/Spectrum/Reference/Heated.lean) compares the squared distances in the two enlarged spaces. The source laws at the two places need not agree.

### Deriving the tail bound from the layout

[Runs.distances](../ZilberPink/Spectrum/Heat/Comparison.lean) uses the same selection for all listed pairs. After selection, fix a listed pair of segments with four unshifted labels. The **difference of squared midpoint distances** tends to zero in the outer limit if one supplies the following `Inputs` at the selected replica indices.

* A designated site has height zero. The number of sites, the heights, the signal ratio and the sum of log dimensions at nonzero heights satisfy the [layout bounds](../ZilberPink/Spectrum/Heat/Envelope.lean), with an eventually bounded outer constant. `Cloud.query_heated` gives these bounds for the padded register from its bit counts and heights.
* At both places every prescribed gate and its inverse satisfy `Short`. The unscaled errors from contractions are bounded in the inner index, so both operator norms are bounded there. It is stronger than the scaled log-norm bound for general gates in [OpenAI, *Adelic comparison*, §H3a](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14267).

Here is a separate tail argument for identity products in that preprint’s framework. The cold product uses a single reference wire at the zero site. Let the other product have site heights $y_j$ and dimensions $d_j$ with product $d$. In the $p$th tensor power, [the sector with $k$ heated copies](../ZilberPink/Spectrum/Heat/Sectors.lean) has squared Frobenius norm $\binom{p}{k}d^p$. The cold site synchronizes the branch words. For temperature $\tau$, gathering distance $S>0$ and threshold $w$ (shift the opposite branch by $-w$), the [binomial bound](../ZilberPink/Spectrum/Heat/Volume.lean) on the join volume per output dimension in either orientation is

$$
A\log(1+\exp((B-w)/A)),\qquad
A=\tau/2+\sum_j(2S+|y_j|),\qquad
B=\frac{\sum_j y_j^2\log d_j}{2S}.
$$

First send $p$ to infinity at a fixed hub, then move the hub to infinity. Set $S=R_*$, the panel signal, and $w=R_*t$. Suppose the number of sites and $\sum_j y_j^2\log d_j/R_*^2$ are at most $C$ eventually. As $\tau+\sum_j |y_j|$ tends to zero in the inner limit, both [integrated tails](../ZilberPink/Spectrum/Heat/Bounds.lean) in signal units are bounded by $H e^H e^{-t/H}$ for $t\ge0$, where $H=2C+1$. A common bound across the outer indices gives [uniformly vanishing quadratic tails](../ZilberPink/Spectrum/Heat/Envelope.lean). The proof does not identify a Gaussian law.

### The tangent lower bound for dyadic gates

The order of a gate and its marks matters when comparing midpoints. [Layout.marked_lower](../ZilberPink/Spectrum/Origin/Dyadic.lean) is a **one-place lower bound**. Its left side is the tangent distance at the reference between two ideal padded midpoints. Its right side is the distance between the actual padded midpoints used in `Runs.distances`. In addition to the product data from `Inputs.product`, it needs the following.

1. At every inner index, both operators of each segment come from a common matrix with a common final row mark. The two column marks can differ. Verifying the two equations at any one embedding suffices. Changing the column mark gives the same right permutation at every embedding and for the ideal gates. This lets the common gate act on the whole segment, including its midpoint.
2. At a representative of the sampled place, the first gate of each segment differs from the specified marked permutation by at most $(C-1)2^{-D}$ in operator norm, eventually in the inner limit. The constant can depend on the segment, outer index and replica count. `Short` alone does not give this accuracy. Replacing the representative by its conjugate preserves the error norm. Use the row and column marks **after** doubling, as in [Cloud.program_bounds](../ZilberPink/Spectrum/Presentations/ArithmeticBounds.lean).

Here Lean follows [OpenAI, *Adelic comparison*, §H3b](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14465-L14485) and the [reference argument in §2](../../main.tex#L977-L1007). Fix the outer parameters, $n$ and $\eta>0$. The dyadic choice of $D$ gives $\eta\sqrt r\le\lambda D<2\eta\sqrt r$ eventually. In panel units $2^{-D}\le e^{-c/\tau}$ for $c=\sqrt n\,\eta\sqrt r\log 2$. The [interval estimate](../ZilberPink/Spectrum/Origin/Intervals.lean) gives agreement throughout the order interval between shifts $a\le b$ of the reference whenever $(b-a)R_*<c$. [Repeated halving and density](../ZilberPink/Spectrum/Origin/Directions.lean) give agreement on every tangent direction. No radius uniform in the outer parameters is required.

## Tensor products of row presentations

The following results formalize parts of [OpenAI, *Adelic comparison for tensors and Hodge filtrations*, §§B4–B5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2657-L2874). They use a [given local evaluation](../ZilberPink/Spectrum/Presentations/Generators.lean), a modular family with nonnegative widths and the distance formula for pairs. They require no formula for the width of a general planar configuration.

**An unchanged factor.** Tensor all variables with the same full-row generator and the equations and output maps with the identity on its register. The [product formula](../ZilberPink/Spectrum/Products/Rows.lean) adds the generator volume once per output dimension. It cancels from [differences of volumes](../ZilberPink/Spectrum/Products/Factor.lean). Multiplying the dimension scale by the number of generator rows preserves shifts, joins, meets, relative laws and [distances between completed midpoints](../ZilberPink/Spectrum/Products/Fixed.lean). The added register may grow. Its generator must be the same at all four ends.

**Complementary rows.** A [wire frame](../ZilberPink/Spectrum/Products/Slice.lean) has $d$ basis labels grouped into $b$ product blocks and an invertible complex change of basis $G$. Write $f(S)$ for the uncorrected total of a subset of rows and $f^*(S^c)$ for the complementary rows of $G^{-\mathsf T}$ at the opposite hub. At temperature $\tau$ and site heights $h_j$, Lean proves

$$
\bigl|f(S)-f^*(S^c)-\tau\log|\det G|\bigr|\le d\,E(b),\qquad
E(b)=\sum_j |h_j|\,(\log b+2\log 2)+\tau(1/2+\log 2).
$$

For an empty register the error is zero. The proof [reflects the positions](../ZilberPink/Spectrum/Products/Kernel.lean) using the same evaluation. It [cancels the auxiliary rows](../ZilberPink/Spectrum/Products/Complement.lean) as the hub goes to infinity at **fixed** $d$. The estimate covers empty and full subsets. At a common scale $s$ with $d/s$ bounded, the residual divided by $s$ vanishes if $E(b)\to 0$. The same holds for the corrected totals. Under the bounds in [Scales](../ZilberPink/Spectrum/Presentations/Families.lean), polynomial growth of $b$ suffices. Neither total nor the determinant term needs to converge separately.

**Why the order of equations does not matter.** Start with two frames. In each, impose some coordinate equations and retain disjoint output coordinates. Independent equation and output rows [extend to a basis](../ZilberPink/Spectrum/Products/Condition.lean). Applying the first system at every index of the second introduces equations even on slots later discarded. The complement of two full strips is a rectangle. [Complementary rows control the strip gap](../ZilberPink/Spectrum/Products/Strips.lean), and [approximate submodularity](../ZilberPink/Spectrum/Products/Subsets.lean) controls deletions.

For register dimensions $d,d'$, output dimensions $r,r'$ and conditional totals $V,V'$, either order and the minimal equations have total within $24dd'(E(b)+E(b'))$ of $r'V+rV'$. [The interchange proof](../ZilberPink/Spectrum/Products/Interchange.lean) identifies the strips with the successive matrix operations. If $dd'/s$ stays bounded and both errors vanish, the three systems represent the **same point of the quotient**. The proof uses inclusion of the systems as well as their volumes. The bound concerns the full register dimensions, even when few outputs are retained.

### Distances with changing spectators

[Small.tensor](../ZilberPink/Spectrum/Products/Spaces.lean) implements the product for [catalogues of wire generators](../ZilberPink/Spectrum/Products/WireCatalogue.lean) at a common signal $R>0$. Each dimension scale is $R$ times the number of outputs, which must be positive. A family has polynomially many variable copies and bounded ratio of total register dimension to scale. The equations and outputs need full joint row rank. Interchange gives a well-defined product on the quotient, with additive normalized volumes. The [extension to completions](../ZilberPink/Spectrum/Products/Compose.lean) is isometric in each argument separately and preserves simultaneous midpoints.

Write $m$ for the metric midpoint. With main endpoints $x_1,\ldots,x_4$ and spectator endpoints $u_1,\ldots,u_4$, set $z_i=x_i\otimes u_i$. At **one evaluation sequence** [Small.heated_midpoints](../ZilberPink/Spectrum/Products/Padded.lean) proves

$$
d(m(z_1,z_2),m(z_3,z_4))^2
=d(m(x_1,x_2),m(x_3,x_4))^2+d(m(u_1,u_2),m(u_3,u_4))^2.
$$

The $x_i$ are arbitrary points of a single completed component of a small presentation space. The four spectator systems and their common cold reference have no equations. Each assigned output matrix is the identity after a bijective numbering of **all** columns. The cold register is concentrated at a zero-height site. For each heated system, with alphabet sizes $d_j$, the [eventual bounds](../ZilberPink/Spectrum/Products/Warmth.lean) are

$$
\#\{\text{sites}\}\le C,\qquad \sum_j |h_j|+\tau/2\le R,\qquad
\sum_j h_j^2\log d_j\le CR^2.
$$

The constant and the distribution of letters among sites may differ for the four endpoints. These hypotheses give integrable tails at the reference. `Layouts.spectator` builds such systems from explicitly numbered product alphabets. For data in `Scales`, the site count and height bounds follow after enlarging the constant. The cold layout and the energy estimate still have to be supplied.

The [tensor metric argument in OpenAI, §B5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L2873-L3013) uses repeated products to construct a Hilbert space of centers. For this consequence, the Lean proof takes a shorter route.

1. In a CAT(0) target, separate isometry and the midpoint inequalities fix the [sum of the two squared diagonals](../ZilberPink/Spectrum/Products/Rigidity.lean). Apply the identity to [three groupings of the factors](../ZilberPink/Spectrum/Products/Permutation.lean) and to one inner pair. The four identities give additivity of the mixed term under products.
2. [Displacement.cross](../ZilberPink/Spectrum/Products/Displacement.lean) is the squared product distance less the two squared factor distances, twice the preprint’s mixed term. Its absolute value is at most twice the product of the factor distances. On $n$ copies of the spectator the term is multiplied by $n$.
3. The energy grows linearly in $n$. Gathering at distance $R\sqrt n$ bounds the **squared** displacement from the reference by $4n(2C+1)^2 e^{2C+1}$. Distances between the spectator midpoints also grow sublinearly. Dividing by $n$ forces the mixed term to vanish. This needs no bound on tensor powers of the main endpoints.

The full Hilbert space of centers and the duality isometry remain unformalized here. The [template theorem in §B6](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L3016-L3138) also treats shared labels and Walsh transforms. These are not automatically identities on all columns. That theorem needs a special choice of functionals and a stabilization by an auxiliary register. The present argument does not implement that step or evaluate the last term of the distance formula from the temperatures.

## What remains for Lemma 2.2

Existence of the minimal modular plane remains open in Lean. The conditional midpoint estimates use the pair distances. Identifying the width of planar configurations for the subsequent calibration is a separate task. For the Hodge experiments one must construct the swap and rectangle, verify the arithmetic inputs and template probabilities, and prove the ideal tangent lower bounds in terms of entropy. The results above do not identify the ideal and actual actions at a heated Hodge state. In particular, we have yet to identify the sampled endpoints with the product points above, prove the two-wire midpoint and temperature formulas of §B6, or establish equality of the spectator corrections at the two sampled places. Leakage and Hodge calibration remain open. See the [remaining arithmetic estimates](TRACE.md#remaining-arithmetic-estimates) and [OpenAI, *Adelic comparison*, §§B, E, G and H](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex).
