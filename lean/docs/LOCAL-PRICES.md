# Local tensor prices and the height estimate

[Tensor comparison](ADELIC-SPECTRUM.md) · [Arithmetic traces](TRACE.md) · [Scope of the formalization](../SCOPE.md)

**The two-leg height bound holds over every number field.** It gives a sharp rank term in the product inequality. For arbitrarily many legs over a totally complex number field, Lean proves [height exclusion and a product inequality](#from-the-square-estimates-to-height-exclusion) on every minimal modular plane. The law is [stationary across all placements](#stationary-prices). With rational place normalization the same law satisfies the [bridge inequality](#the-bridge-inequality). Existence of the plane remains unproved here.

Build these proofs and their dependencies from the `lean` directory with

```sh
lake build ZilberPink.Spectrum.Volumes.Mean ZilberPink.Spectrum.Volumes.Packets ZilberPink.Spectrum.Adelic.Measures ZilberPink.Spectrum.Adelic.Disk
```

## What the matrix bound says

Let $A$ be a nonzero rectangular matrix over a number field $K$, with rank $r$. Fix a finite set $S$ of places containing the infinite places, with entries of $A$ integral outside $S$. Use the Frobenius norm $F_v$ at infinity and the maximum absolute value of the entries elsewhere. For $\delta>0$ and reals $a_v$ with

$$
\sum_{v\in S} w_v a_v < \tfrac12\log r ,
$$

[§A3's simultaneous decompositions](../ZilberPink/Spectrum/Local/MatrixHeight.lean) are impossible for all sufficiently large $n$. The proposed decompositions, separately at each $v\in S$, are

$$
A^{\otimes n}=E_v+Z_v,\qquad F_v(E_v)\le e^{na_v},\qquad
\operatorname{rank} Z_v\le r^n e^{-n\delta}.
$$

Both summands have entries in $K$. The bounds allow zero summands. For the identity matrix, taking $E_v=A^{\otimes n}$ and $Z_v=0$ gives equality at the threshold. The matrix theorem does not require $S$ to contain the dyadic places.

- Every [two-leg tensor class](../ZilberPink/Spectrum/Local/Minor.lean) is the common label of size its rank. Choose one nonvanishing minor of size $D=r^n$ of each power and use it at **all** places.
- In each surviving term of the determinant expansion by rows, at most $\operatorname{rank} Z_v$ rows come from $Z_v$. Divide those rows by $\eta\ge1$ at infinity. The [determinant bound](../ZilberPink/Spectrum/Local/Determinant.lean) after restoring the factors is at most

$$
\eta^{\operatorname{rank} Z_v}
\left(\frac{2(F_v(Z_v)/\eta+F_v(E_v))}{\sqrt D}\right)^D .
$$

  The finite-place bound uses $\max(F_v(Z_v)/\eta,F_v(E_v))$ in place of the fraction.
- Put $\eta=\max(1,F_v(A)e^{-a_v})^n$. Divide the logarithm by $nD$. The rank error tends to zero. The square root of $D$ leaves a term $\tfrac12\log r$ at infinity. Outside $S$ the determinant is integral, so the product formula contradicts the proposed strict bound.

## General tensors

For a fixed list of legs, take a spectral point $f$ monotone for ordinary tensor restrictions. Write $q=\tau/(W+\tau)$ for $\tau>0$ and width $W\ge0$. At each place $v$ start from

$$
c_v(A)=f(A)^{1-q} F_v(A)^q,\quad
R_v(A)=\inf_{A=\sum_i A_i}\sum_i c_v(A_i),\quad
p_v(A)=\lim_{n\to\infty}R_v(A^{\otimes n})^{1/n}.
$$

The infimum is over ordinary sums in one format. Here $p_v$ is exponentiated. Multiply $\log p_v$ by $W+\tau$ to recover the preprint's logarithmic convention on nonzero arrays.

1. The [weighted cost](../ZilberPink/Spectrum/Local/Cost.lean) satisfies the extraction and multiplication bounds. [Fekete's lemma and the envelope](../ZilberPink/Spectrum/Local/Envelope.lean) give the limit on nonzero arrays and identify it as the **maximum** of $\psi_v(A)$ over a compact space of multiplicative functionals. Each is subadditive for ordinary sums and inherits linear inequalities among three $R_v$ values that hold after tensoring by every additional nonzero array. The maximizer may depend on $A$.
2. The [maximization proof](../ZilberPink/Spectrum/Local/Compactness.lean) uses positive functions and normalized sums of translates. Cesàro sums give a lower bound on every translate in one direction. On a minimal compact invariant set the averaging maps are onto. Lifting a coordinate minimum gives exact proportionality in every direction.
3. [Short decompositions](../ZilberPink/Spectrum/Local/Decomposition.lean) exist at every rate strictly above the limit. Grouping the words in a fixed decomposition by multiplicities gives polynomial length. The polynomial can depend on the excess in the rate.
4. For $0<q<1$ a [height exclusion](../ZilberPink/Spectrum/Local/Product.lean) for all eligible finite sums gives a [single Borel probability distribution](../ZilberPink/Spectrum/Local/Selection.lean) satisfying the corresponding inequalities **in expectation**. Each finite set of constraints is tested by integer multiplicities of tensor factors. Convex separation and compactness supply the distribution. An additive bonus in the conclusion requires the corresponding strengthened height hypothesis.

## Place conventions

The [place construction](../ZilberPink/Spectrum/Local/Places.lean) counts real embeddings once and complex places twice. It divides all weights by $[K:\mathbb Q]$. At a finite place start with Mathlib's prime-norm absolute value and unnormalized weight one. For **any** $D_v>0$ raise that absolute value to power $1/D_v$ and multiply its weight by $D_v$ **before** forming local costs. This preserves weighted log norms, though individual local prices can change.

Choose `Scaling.standard K` to use Mathlib's values. With `Scaling.rational K`, the finite absolute value restricts to the usual $p$-adic absolute value on $\mathbb Q$, and the weights above $p$ sum to one. The rescaling factor equals the ramification index times the residue degree. Its identification with the degree of the completion over $\mathbb Q_p$ is outside the formalization. No such identification is needed for the estimates quantified over every positive rescaling.

## Labels and matrix sectors

For $0<q<1$ on two legs the [matrix distribution](../ZilberPink/Spectrum/Local/MatrixPrices.lean) satisfies all partial product inequalities with bonus $\tfrac q2\log r$. On one set of full measure, for **all** places simultaneously, each common label of size $k>0$ costs $k^u$ with $u=1-q/2$ at infinity and $u=1-q$ at finite places. The [direct sum rule](../ZilberPink/Spectrum/Local/DirectSum.lean) then holds for every pair of arrays on these two legs,

$$
\psi_v(A\oplus B)^{1/u}=\psi_v(A)^{1/u}+\psi_v(B)^{1/u}.
$$

For more legs this rule requires exact prices of the common labels. Given a minimal modular plane, the [shared-label estimate](#contribution-of-shared-labels) supplies these prices. The [stationary law](#stationary-prices) is compatible across placements.

At a dense complex embedding the [exponentiated local prices](../ZilberPink/Spectrum/Local/Entries.lean) [extend continuously](../ZilberPink/Spectrum/Local/Completion.lean) to all complex arrays in each format, including zero. Continuity of the logarithmic price as the matrix varies is proved away from zero. A totally imaginary number field has this density at every embedding. For a fixed placement with nonempty column-leg set, [`archPrice`](../ZilberPink/Spectrum/Local/SectorPrice.lean) supplies all the laws of [`Thermal.Matrices.LocalPrice`](../ZilberPink/ThermalLocal.lean), including the ordinary sum bound at width $W+\tau$. Its bound for a nonzero arithmetic sector uses the Frobenius norm of the sector before distributing the columns. Evaluation at each complex matrix is continuous and integrable against finite Borel measures on the character space. This construction also works at $W=0$.

The two-leg result does not apply automatically to a constant matrix with a column index distributed over several sites. The [bridge inequality](#the-bridge-inequality) supplies the needed estimate under the plane hypothesis. Lemma 2.2 still requires a comparison of two sets of embeddings.

## Comparison on the retained sites

There is a separate conditional result for arbitrarily many legs. Each of the retained, full and tile lists has at least two sites. It implements the selection and simulation steps in [§A5 of *Adelic comparison for tensors and Hodge filtrations*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1174-L1289). The two [square estimates in §A4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L959-L986) and the tile gap are inputs to this step. The proof below obtains the tile gap from a hypothetical failure of the height estimate.

Fix a spectral point on the retained sites, an open neighborhood $U$ of it in the ordinary spectrum, a positive width $W$ and margins $2<N<M$.

1. [Differences of logarithms](../ZilberPink/Spectrum/Boundary/Approximation.lean) of positive evaluations, divided by a positive integer, approximate every continuous real function on the spectrum uniformly. The proof uses the lattice Stone–Weierstrass theorem. The log of a sum of powers approximates the maximum.
2. [Select three nonzero classes](../ZilberPink/Spectrum/Boundary/Selection.lean) $C,D,Y$ and one integer $m>0$ independently of the finer grid and $J$. At the reference point $Y$ has strictly smaller value than $D$. For every full product $G\ne0$, the first square estimate near $U$ implies $D^J\preceq G^m C^J$ in the **blocked** order. At a full spectral point where the retained width is zero, no lower estimate is needed. Each class has an [integral representative](../ZilberPink/Spectrum/DirectSum.lean).
3. Place the tiles away from the retained sites. For the other direction of comparison, fix the tile and two arrays in its format, corresponding to $E_v,Z_v$. The [type sums](../ZilberPink/Spectrum/Boundary/Types.lean) count occurrences of the second array. A *closure* is a restriction of a product of types and the other factors to the retained sites. [The upper estimates](../ZilberPink/Spectrum/Boundary/Estimates.lean) use **one** ordinary extension of each point in $U$. Outside $U$ the [rank cost](../ZilberPink/Spectrum/Boundary/Rank.lean) depends only on the dimensions of the scaffold at the retained sites. For a list of closures with total length $L>0$ the product is strictly cheaper than $Y^{JL}$ at **every ordinary** spectral point, provided the fraction of $Z_v$ occurrences in the whole list is at least the specified rational $\alpha$. The list can include individual closures below that threshold.
4. Fix $J$, the place $v$ and a finite list of possible closures. Each closure of length $\ell$ must have the format of the $\ell$th power of one fixed array, which in §A5 is a representative of $D^J$. For any $\epsilon>0$, [exact simulation](../ZilberPink/Spectrum/Boundary/Simulation.lean) gives each such product from $Y^{JL}$ with at most $C_\epsilon e^{\epsilon L}$ terms. The integral maps have bounded block sizes, draw from a finite set of entries and preserve each whole chunk, including nonconsecutive positions. All terms share one scalar $k^{-r}$ with a fixed positive integer $k$ and $r\le L$. The [finite generation proof](../ZilberPink/Spectrum/Boundary/Blocks.lean) applies Dickson's lemma to the chunk counts and an additional integer coordinate for the total weight after clearing denominators.

The proof of strict comparison assumes the extension and width bounds, a bound on the average tile error, a mixture gap, a bound on the retained dimensions and an inequality involving the tile count. The last inequality follows eventually if the tile count $|\beta|$ before repetition divided by $J^2$ tends to one.

### Decomposing the full tensor power

The [grid in the formalization](../ZilberPink/Spectrum/Boundary/Grid.lean) represents the class $R=G^m\operatorname{place}_\phi(C)^J$ where $\phi$ includes the retained sites in the full list. A closure of a grid type satisfies the restriction condition used in the simulation. For the closure estimates the two arrays need not sum to the tile. When they do, the sums of complementary selections of types recover $R^n$. The partition identity holds for any test on the total count of $Z_v$. It follows by tracking counts as exponents of a polynomial. It allows maps with different partitions to act on the **same** selected array.

Here is the [discarded norm bound](../ZilberPink/Spectrum/Boundary/Discard.lean) from the [last paragraph of §A5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1287-L1299). Let $t=m|\beta|$ count all tiles in $R$, including repetitions, and $B$ denote the product of the other factors. Suppose $F(E_v)\le \exp(u)$, $F(Z_v)\le \exp(z)$, $u\le-100$ and $(1-\alpha)u+\alpha z\le-100$. For the terms with fewer than $\alpha nt$ occurrences of $Z_v$, their sum $\mathcal F_v$ satisfies

$$
F(\mathcal F_v)\le F(B)^n e^{-99nt}.
$$

This holds both for Frobenius norms and for maximum norms. In particular, if $t\ge J^2/2$ and $\log F(B)\le39J^2$, the right-hand side is at most $e^{-10J^2 n}$. The proof bounds each term by its binomial multiplicity times its norm bound. Summing the multiplicities costs at most $2^{nt}$.

## From the square estimates to height exclusion

[Square.minimal_price_height](../ZilberPink/Spectrum/Square/Amplification.lean) proves [Lemma A.6 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L836-L858) **given a minimal modular spectral family on the Euclidean plane**, over a totally complex number field. Homogeneity follows from minimality. At [width zero](../ZilberPink/Spectrum/Square/Amplification.lean) the strict price gap forces the remainder to vanish. The product formula then excludes a negative weighted sum of error rates. The zero tensor is always allowed as a remainder.

**Existence of the plane is unproved in Lean.** The preprint [uses](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L751-L765) [OpenAI, *Arithmetic tensor geometry*, Theorem 5.8](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1279-L1285). Lean proves that the existence of a minimal plane satisfying the height bound is equivalent to [failure of one rational blocked comparison](ADELIC-SPECTRUM.md#one-comparison-on-four-legs). This equivalence concerns the tensor spectrum. It does not characterize Zilber–Pink.

At a **fixed placement of positive width** and a fixed norm exponent $0<q<1$, `Square.minimal_distribution` gives one probability law for the product inequality in expectation. The law works for every nonzero tensor and every finite set of places outside which the local norm of that tensor is at most one. To obtain this version of the height bound, adjoin the missing infinite and dyadic places. Use rate zero and take the full tensor power as error there. The [shared-label argument](#contribution-of-shared-labels) strengthens the bound and allows a sharper choice of law.

### A discrete proof on the square

Lean proves a [version of §A4 sufficient for height exclusion](../ZilberPink/Spectrum/Square/Amplification.lean). The [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L956-L1173) uses a radial kernel, barycenters and a random shift. The proof here uses finite directional averages, with no shift to choose.

- The [retained mesh](../ZilberPink/Spectrum/Square/Mesh.lean) is a finite net in $[-1,2]^2$. Each scale $J=(k+1)^2$ has a separate hidden grid in the unit square. Its [tile origins](../ZilberPink/Spectrum/Square/Grid.lean) have a fixed margin in lattice units and density tending to one. The [arithmetic implication](../ZilberPink/Spectrum/Square/Height.lean) only needs arbitrarily large scales.
- The [mean of a finite list](../ZilberPink/Spectrum/Square/Average.lean) is a limit of repeated midpoint operations. Its permutation symmetry allows a cyclic shift in one [smoothing direction](../ZilberPink/Spectrum/Square/Smoothing.lean). Only the two endpoints enter the bound on a short step. The sum of the [distance deficits](../ZilberPink/Spectrum/Square/Increments.lean) telescopes along a long segment. Outside a small exceptional set, one step count works for all tests. [Joint price convexity](../ZilberPink/Spectrum/Square/Prices.lean) then bounds the short-step prices.
- The [upper bound](../ZilberPink/Spectrum/Square/Upper.lean) uses an ordinary spectral extension. The [lower bound](../ZilberPink/Spectrum/Square/Lower.lean) must hold for every modular extension. If the scaffold is cheap, its [row and column constraints](../ZilberPink/Spectrum/Square/Lines.lean) force the hidden sites close to the mesh in mean. Finitely many tests of minimality on a finer grid give the lower bound for the original tiles by [averaging and counting fibers](../ZilberPink/Spectrum/Square/Coarsening.lean).

The [formal estimates](../ZilberPink/Spectrum/Square/Estimates.lean) allow an upper witness for each place. The construction tests all alternatives together. The width allowance depends only on the tile positions. The lower bound determines the cost of a label, before the retained mesh and the open neighborhood of its reference spectral point are chosen.

### Balancing and lifting

The [lattice approximation](../ZilberPink/Spectrum/Local/Lattice.lean) controls all possible remainders in a given tensor power uniformly. [Simultaneous balancing](../ZilberPink/Spectrum/Local/Balance.lean) uses powers of prime ideals and Dirichlet’s unit theorem. Failure of height exclusion would give one tile and a common cutoff with both the norm and price margins of [§A3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L836-L917).

The [transfer theorem](../ZilberPink/Spectrum/Lifting/Transfer.lean) implements [§A6](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1302-L1502). Its order of choices matters.

1. Fix the retained tensors and the requested precision. The discarded part decays at a rate quadratic in the scale. The required precision and the log dimension grow at most linearly.
2. Obtain the original blocked comparison. [Choose the extension and enlarge the blocks](../ZilberPink/Spectrum/Lifting/Choice.lean) before choosing the length of the power or the seed partition. The rounded map entries lie in a fixed finite set. The scalar lifts have an exponential bound.
3. Use [first and second moments](../ZilberPink/Spectrum/Lifting/Moments.lean) and the [truncated expansion](../ZilberPink/Spectrum/Lifting/Expansion.lean). At the distinguished embedding the error is measured on the **whole input**. At every other embedding it is measured on the **discarded part**.
4. [Take the trace](../ZilberPink/Spectrum/Lifting/Trace.lean) of integral linear forms and [patch the coefficients](../ZilberPink/Spectrum/Lifting/Coefficients.lean) to one dyadic sum. [Exact simulation](../ZilberPink/Spectrum/Lifting/Grid.lean) and [removal of the batching](../ZilberPink/Spectrum/Lifting/Chunks.lean) give a blocked comparison ruled out by the center of the spectral window.

Only the map entries need centering. The [choice theorem](../ZilberPink/Spectrum/Lifting/Entries.lean) controls every output and every allowed set of unchanged chunks for one term at a time. The [finite-place proof](../ZilberPink/Spectrum/Lifting/FinitePlaces.lean) clears a common denominator $D$, reduces modulo a power of two times $D$ and divides by $D$. The resulting archimedean bound is independent of $D$.

This tensor trace is distinct from the trace comparison in Lemma 2.2 of the manuscript. The comparison of the two collections of embeddings in Lemma 2.2 remains unproved in Lean.

## Contribution of shared labels

Continue to assume a totally complex number field and a minimal modular plane. Let $T$ contain $k$ shared binary labels on nonempty subsets of the legs. Each label is an independent tensor factor. [`Parity.Carries`](../ZilberPink/Spectrum/Parity/Amplification.lean) permits permutations of the local bases. Mutual linear restriction alone need not preserve the norms.

[`Parity.label_price_height`](../ZilberPink/Spectrum/Parity/Height.lean) replaces zero in the height bound by $k\log(2)/2$. In other words, if
$$
\sum_{v\in S}n_v a_v < \tfrac12 k\log 2,
$$
then for any fixed $\delta>0$ and every sufficiently large $m$, simultaneous decompositions $T^{\otimes m}=E_v+Z_v$ with $F_v(E_v)\le e^{m a_v}$ and $H(Z_v)\le m(H(T)-\delta)$ are impossible. Here $T\ne0$, a zero remainder is allowed, and $F_v(T)\le 1$ outside the finite set $S$. This includes zero width.

At fixed positions of positive width and fixed $0<q<1$, [`Parity.minimal_prices`](../ZilberPink/Spectrum/Parity/Prices.lean) gives one law with two guarantees.

- **In expectation**, $\sum_{v\in S} n_v (\log\psi_v(T)-(1-q)\log f(T))\ge qk\log(2)/2$. This holds for every eligible $T,k,S$, including $k=0$.
- **Almost surely and on the entire support of the law**, every shared label of size $r>0$ on any nonempty set $A$ of legs costs $r^u$ at every place. Here $u=(1-q)\operatorname{width}_f(A)$ at finite places. At infinity add $q/2$. [Direct sums on $A$](../ZilberPink/Spectrum/Local/Alphabets.lean) add after taking the $1/u$ power if $u>0$, and take the maximum if $u=0$.

### Why the label contributes half a logarithm

The proof adapts [*Adelic comparison*, §A8](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1676-L1840). The key is a lower bound for codes with several ways of recovering the same record.

1. [Copying a readable bit](../ZilberPink/Spectrum/Gathering/Copy.lean) costs at most the increment in shared-label price. [Local integer tests](../ZilberPink/Spectrum/Gathering/Tests.lean) create the copy and return an independent bit to the readers.
2. For an unsigned binary code with $2^d$ records, let each $I_i$ be a set of $d$ bits from which the record can be recovered. If the bits have positions $y_j$, the [code price](../ZilberPink/Spectrum/Gathering/InformationSets.lean) in natural-log units $H(T_b)$ is at least $\log 2$ times the spectral width of the list $(\sum_{j\in I_i}y_j)_i$. Lean’s `Code.price` is $H(T_b)/\log 2$. Gather the bits at distant points and extract a diagonal. A [quadratic upper bound on width](../ZilberPink/Spectrum/Gathering/Tangents.lean) controls the copying cost.
3. In a box with $M$ origins, each pivot of the [parity sweep](../ZilberPink/Spectrum/Parity/Sweep.lean) supplies such a set. Its position sum is $Mx_i+c$ with the same $c$ for every pivot. The sweep uses an abstract lattice coordinate, so projected positions may coincide.
4. Random signs and check values at infinity multiply the [mean squared norm of the error](../ZilberPink/Spectrum/Parity/Signs.lean) by $2^{\#\mathrm{external\ bits}-\#\mathrm{checks}}$. [Local corrections](../ZilberPink/Spectrum/Parity/Transfer.lean) restore the same ideal tensor. The maps can depend on the place and error. Fix the box first, then let $m$ grow. The [price of the remainder](../ZilberPink/Spectrum/Parity/Grid.lean) retains a strict gap. The height bound on the corrected tensor gives the contradiction.

OpenAI, *Arithmetic tensor geometry*, [§§7.1–7.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1867-L1967) gives the copying and decoding arguments. Its [§8.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2134-L2200) gives the parity construction. The proof above does not require the [Gaussian cut formula of Theorem A.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7044). That general cut formula remains unproved here.

## Stationary prices

[Adelic.stationary_plane_iff](../ZilberPink/Spectrum/Adelic/Product.lean) identifies the remaining existence question for these estimates. Fix a totally complex number field $K$ and a scaling of its finite places. Failure of the [rational comparison on four legs](ADELIC-SPECTRUM.md#one-comparison-on-four-legs) is equivalent to existence of **one minimal modular plane for all $\tau>0$**, with the following joint law at each $\tau$.

The [stationary comparison](../ZilberPink/Spectrum/Adelic/Product.lean) works on any such plane. Its geometric log price is $H$. Write $P_v$ for the local log price, $n_v$ for the place weight, and $F_v$ for the coefficient norm. The same regular Borel probability works for every placement and place. Translating all positions leaves the law invariant. For every nonzero arithmetic tensor $T$,

$$
\sum_v n_v\big(\mathbb E P_v(T)-H(T)\big)\ge 0,
\qquad
\sum_v n_v\,\mathbb E\big[H(T)+\tau\log F_v(T)-P_v(T)\big]\le\tau h(T).
$$

Both series converge absolutely. The height $h(T)=\sum_v n_v\log F_v(T)$ has only finitely many nonzero terms. Each gap inside the second expectation is nonnegative. The product inequality is for expectations.

### From finite positions to the full plane

1. [Charts](../ZilberPink/Spectrum/Adelic/Charts.lean) contain the points of all tests in a finite list. Two auxiliary points ensure positive width even when all tested positions coincide. Take [limits of the finite tests](../ZilberPink/Spectrum/Adelic/Selection.lean), then [average over translations](../ZilberPink/Spectrum/Adelic/Translations.lean). Regularization turns equality of integrals into equality of measures.
2. Every evaluation satisfies the [placement and product rules](../ZilberPink/Spectrum/Adelic/Rules.lean), [sharp label and direct sum rules](../ZilberPink/Spectrum/Adelic/Labels.lean), [movement bound](../ZilberPink/Spectrum/Adelic/Operations.lean) and [restriction bounds](../ZilberPink/Spectrum/Adelic/Operators.lean). For $s$ listed legs the [ordinary sum](../ZilberPink/Spectrum/Adelic/Addition.lean) is bounded above by the soft sum at scale $W+(s+1)\tau/2$ at infinity and $W$ elsewhere. Here $W$ is the spectral width. At scale zero use the maximum. This estimate counts coincident legs separately. The configuration type requires at least two legs.
3. The [exponential of the price](../ZilberPink/Spectrum/Adelic/Completion.lean) extends continuously in a fixed format. The [pushforward to each completed field](../ZilberPink/Spectrum/Adelic/Measures.lean) preserves stationarity and expected log prices on nonzero arithmetic tensors. Every function in the support comes from some joint evaluation across all placements. [Complex placement rules](../ZilberPink/Spectrum/Adelic/ComplexRules.lean) and [operator bounds](../ZilberPink/Spectrum/Adelic/ComplexOperators.lean) use the Euclidean norm. [Finite-place rules](../ZilberPink/Spectrum/Adelic/FiniteRules.lean) use the adic completion’s norm with scalar exponent $\tau/D_v$ for scaling factor $D_v$.
4. [Harmonic comparison](../ZilberPink/Spectrum/Adelic/Disk.lean) holds along every holomorphic disk of coefficient arrays continuous up to its boundary. At infinity the log price is continuous in the extended reals and equals $-\infty$ exactly on zero arrays. Lean proves this disk criterion for plurisubharmonicity by polynomial approximation and dilation of a holomorphic function with prescribed harmonic real part.

These results implement much of [OpenAI, *Adelic comparison*, Theorem A.1 and its gap estimate](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L436). [Uniform.bound](../ZilberPink/Spectrum/Adelic/Operations.lean) requires geometric and norm bounds on every common chart with arbitrary extra legs. The general formulation for prescribed linear operations and the identification of $W$ with Gaussian mean width remain open in Lean.

## The bridge inequality

The Frobenius norm at infinity can cost an extra $\sqrt d$ compared with an operator norm. The [bridge of OpenAI, *Adelic comparison*, Proposition A.12](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1908-L2010) recovers the corresponding log term up to two explicit losses.

[Adelic.stationary_bridges](../ZilberPink/Spectrum/Bridge/Statement.lean) gives one law satisfying the bridge for all placements, displacements and nonzero arithmetic tensors. It assumes the minimal modular plane, the totally complex field, $\tau>0$ and the [normalization above two](../ZilberPink/Spectrum/Bridge/Recovery.lean). At each such place $|2|_v=1/2$ and their weights sum to one. The rational scaling has both properties.

Select disjoint sets of left and right legs, each of total dimension $d$. To obtain $T'$ move them left and right by $g>0$ and keep all other legs still. Put $m=H(T)+2g\log d-H(T')$ and let $\Sigma_2$ be the set of infinite and dyadic places. [Phase.bridge](../ZilberPink/Spectrum/Bridge/Statement.lean) gives

$$
\sum_{v\in\Sigma_2} n_v(\mathbb E P_v(T)-H(T))+
\tau\sum_{v\notin\Sigma_2} n_v\log F_v(T)
\ \ge\ \tfrac{\tau}{2}\log d-2m-
g\log_2 d\,\log\cosh(\tau\log(2)/g).
$$

Lean proves $m\ge0$ and identifies the left side with [the height times $\tau$ less the expected gaps in $\Sigma_2$](../ZilberPink/Spectrum/Bridge/Cost.lean).

- The [midpoint operation](../ZilberPink/Spectrum/Bridge/Phase.lean) on two bits multiplies the Euclidean norm by $1/\sqrt2$. The Smith form of a sign matrix determines the dyadic price. [One shared bit](../ZilberPink/Spectrum/Bridge/Recovery.lean) recovers the input with the two positions exchanged.
- [Induct on disjoint matches](../ZilberPink/Spectrum/Bridge/Matches.lean). In a [box of translated copies](../ZilberPink/Spectrum/Bridge/Box.lean), the price of moving the unmatched bits is bounded by their number times $g\log 2$. Fix the bit count and let the box grow.
- For general alphabets, [encode each power in bits](../ZilberPink/Spectrum/Bridge/Padding.lean) and balance the two counts by zero padding. Let the power grow. If either side has no legs, the dimension is one and the partial product inequality suffices.

[The estimate for scored constant matrices](MATRIX-VOLUMES.md) applies the bridge to the unscored sectors. It uses $\log\cosh t\le t^2/2$ only after the exact bound.

## Sources

The definitions and targets follow OpenAI, *Adelic comparison for tensors and Hodge filtrations*, [§A1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L326-L339), [§A3, Lemma A.6](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L836-L858), and [§§A7–A9](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1503-L1907). For earlier arguments see OpenAI, [*Arithmetic tensor geometry*, Corollary 8.4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2420-L2460) on simultaneous selection and [*The matrix multiplication exponent is nine fourths*, §§5.1–5.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf) on direct sums and mixed products.

The uniform copy bound used in the simulation is the strict comparison of Strassen's spectral theory as stated in OpenAI, [*Arithmetic tensor geometry*, Proposition 3.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L609-L636). Its [Lean proof](../ZilberPink/Spectrum/Comparison.lean) uses a multiplier in the semiring.

The compact averaging proof avoids differentiating the envelope. The direct sum proof uses the binomial theorem. The two-leg proof uses matrix minors and does not require the square or trace arguments.
