# Spectral comparison for tensors over a number field

[Mathematical status](../THEOREM.md) · [Trace comparison](TRACE.md) · [Proofs by topic](README.md)

For finite arrays with at least two legs, [`Raw.blocked_iff`](../ZilberPink/Spectrum/Duality.lean) proves the equivalence

$$
 X\preceq Y\quad\Longleftrightarrow\quad
 \varphi(X)\leq\varphi(Y)\quad\text{for every modular spectral point }\varphi .
$$

Both tensors may be zero. The [spectrum is nonempty](../ZilberPink/Spectrum/DirectSum.lean). The proof constructs the order and establishes its properties over every number field. This formalizes a comparison used in [OpenAI, *Adelic comparison for tensors and Hodge filtrations*, §A2, Definition A.2 and Lemmas A.3–A.4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L571-L749). The manuscript’s Lemma 2.2 still requires a comparison between embedding packets.

## What the order measures

A [restriction](../ZilberPink/Spectrum/Restriction.lean) applies one matrix per leg of $Y$ to obtain $X$. [Tensor classes](../ZilberPink/Spectrum/Semiring.lean) identify arrays that restrict to one another. Addition is direct sum, multiplication is the tensor product with corresponding legs grouped, and $m$ is a common label of size $m$. A spectral point is a monotone unital semiring homomorphism into the reals. Its values on nonzero classes are at least one.

[`Raw.Blocked`](../ZilberPink/Spectrum/Blocked.lean) tests all sufficiently long powers. Fix $u>1$, a precision $w$ and a seed size bound $b$. For every partition of the $n$ positions into seeds of size at most $b$, at most $u^n$ terms must approximate $X^n$. Each term groups whole seeds, applies integral local maps to the corresponding powers of $Y$ and uses one dyadic scalar. The bounds on block length, the finite set of matrix entries, the exponential bounds on the scalar and its denominator, and the length threshold are chosen before the partition and $n$. Each error entry is a multiple of $2^{wn}$ in the ring of integers plus one residual of absolute value at most $2^{-wn}$ at every complex embedding. The multiple is common to all embeddings.

## Proof of the equivalence

- [Semiring comparison](../ZilberPink/Spectrum/Comparison.lean) converts strict inequalities into a constant copy bound at every power. Weak inequalities allow any positive exponential rate eventually. The [separation argument](../ZilberPink/Spectrum/Extension.lean) uses a sum of squares divided by positive coordinates. Clearing denominators leaves just one monomial opposite a polynomial.
- [Integral maps](../ZilberPink/Spectrum/IntegralMaps.lean) show that exact restriction passes the blocked test. [Composition](../ZilberPink/Spectrum/Composition.lean) makes each outer partition the seeds of the inner comparison. [Direct sums](../ZilberPink/Spectrum/DirectSum.lean) group words by their counts in large blocks. All words of one pattern use the same terms. [Short subwords](../ZilberPink/Spectrum/Subwords.lean) use exact maps at the precision of the full word.
- [Shared labels](../ZilberPink/Spectrum/Labels.lean) retain the ordinary order on natural numbers. A determinant congruent to one modulo two has some conjugate of size at least one. Too few labels would force the [determinant bound](../ZilberPink/Spectrum/Determinant.lean) below one at every embedding.
- [Batches](../ZilberPink/Spectrum/Batches.lean) remove the extra copies in the asymptotic comparison. Normalize one target entry to one and choose an integral supply. Pad each large group to a multiple of the batch length. Evaluating the auxiliary target coordinates costs nothing. Longer groups make the exponential rate for expanding the auxiliary inputs arbitrarily small.

[Strassen’s *The asymptotic spectrum of tensors*](https://doi.org/10.1515/crll.1988.384.102) established the underlying comparison principle. See also [Wigderson and Zuiddam, Theorems 3.22 and 4.16](https://doi.org/10.1090/bull/1880) and [Fritz on preordered semirings](https://arxiv.org/abs/1810.08667). The Lean proofs use a bounded semiring, cancellation, total extensions and rational cuts. The padded batches above replace the grouping by seed cardinality in §A2.

## Rational points and placement

The [unrestricted rational test](../ZilberPink/Spectrum/RationalMaps.lean) matches [OpenAI, *Arithmetic tensor geometry*, §5.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L925-L948). Using dyadic matrices on direct copies is equivalent to using a sum of integral restrictions with one dyadic scalar each. [Projection to rational coordinates](../ZilberPink/Spectrum/RationalExtension.lean) proves that blocked comparison after scalar extension implies this rational test. One diagonal entry of the multiplication matrix in an integral basis gives a projection fixing $1$. [Bounds in terms of the conjugates](../ZilberPink/Spectrum/Coordinates.lean) control its effect on the error.

A rational point monotone for the unrestricted test on integral representatives extends to a blocked point over the number field. [The family version](../ZilberPink/Spectrum/FamilyExtension.lean) preserves every weighted rational evaluation. It requires rational monotonicity at configurations of nonzero width. **The two preorders over $\mathbb Q$ have not been identified.** A [stronger extension](../ZilberPink/Spectrum/FieldExtension.lean) needs only the blocked comparison on both sides.

On rational tensors, extension to any number field preserves and reflects the blocked order. Group the given seeds first so that each new seed has length at least $m$. A comparison over the number field must keep these groups intact. Expand the integral maps in a basis separately on each block and leg. There are at most $n/m$ blocks. Taking $m$ large absorbs the number of choices into any prescribed exponential rate. Projection keeps the matrix entries in a fixed finite set of rational integers. The scalar absorbs the products of basis elements. Every compatible rational blocked family extends with the same widths and **all** rational evaluations, even where the width vanishes. A minimal family with nonnegative widths realizing the given metric has a minimal extension.

For the geometric constructions see [OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, Proposition 3.3 and Corollary 3.4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex), [*Arithmetic tensor geometry*, §§3 and 5](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex) and [the proof of Lemma A.5 in *Adelic comparison*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L751-L832).

- [Finite insertion](../ZilberPink/Spectrum/ModularMidpoint.lean) preserves every padded evaluation and realizes any prescribed fraction of a distance. For rational fractions, balance two bundles of wires. One contraction witnesses the target bound. The supply bound must hold for **every contraction at every power**. Compactness gives the real fractions.
- [Normalization](../ZilberPink/Spectrum/Normalization.lean) handles sublists, grouping and repetitions. [Width and transport](../ZilberPink/Spectrum/Transport.lean) bound the width between the diameter and any connecting network’s length. Moving one leg costs at most the distance times the natural logarithm of its dimension.
- [Joint convexity](../ZilberPink/Spectrum/Convexity.lean) holds when every leg moves the same fraction between two configurations. The [exterior identity](../ZilberPink/Spectrum/Exterior.lean) splits one index. To bound the two adjacent dimensions, maximize $\binom{N}{j}/r^j$ for a positive weight $r$. Pairing the two mixed endpoint choices gives the inductive step. This synchronized special case over a field suffices for the geodesic construction.
- [Geodesic extension](../ZilberPink/Spectrum/Geodesics.lean) takes one finite blocked spectral point to a complete metric space. The image list has width one and the same semiring homomorphism. Labels at distance zero coincide. Interpolants for finite sets of [segment expressions](../ZilberPink/Spectrum/Segments.lean) persist in an ultralimit. Joint convexity controls interpolation on the completion.
- [Arbitrary joint endpoint laws](../ZilberPink/Spectrum/Coupling.lean) follow for modular families over a number field. Apply Jensen’s inequality on a product of geodesic segments in the extension, then restrict to the original positions. The interpolation fraction may differ between legs. There is no independence requirement.
- [Minimality and homogeneity](../ZilberPink/Spectrum/Homogeneity.lean) hold on any real normed space **given** one compatible family with nonnegative widths realizing its distances. Domination at the size-two diagonal bounds the widths of competitors, so compactness applies even when the widths vary. A minimal family is homogeneous because convexity bounds its rescaled prices from above. Every such family on a normed space is translation invariant. On the [real line](../ZilberPink/Spectrum/Line.lean) existence is unconditional and width equals span.

At unit scale the wire distance is $\log\varphi(\mathrm{wire})/\log 2$. It can vanish between distinct labels. Prices on nonzero tensors use natural logarithms. Identities extended to the zero tensor use Lean’s $\log 0=0$ convention. The sources assign the zero tensor price $-\infty$.

## Curvature and the square test

[The extension theorem](../ZilberPink/Spectrum/Hadamard.lean) proves the first assertion of Lemma A.5. Over a number field, a finite metric space carrying compatible prices for either ordinary or blocked comparison embeds isometrically in a complete geodesic space with prices monotone for the same order. Use `SpectralFamily.hadamard_extension` with `OrderKind.ordinary` or `OrderKind.modular`. All original prices are preserved. The target satisfies the CAT(0) squared-distance inequality and comparison between points on the sides of any triangle with its Euclidean model.

[The plane criterion](../ZilberPink/Spectrum/Plane.lean) reduces the remaining existence assertion to one spectral point on four legs. A **single positive scale** times its six wire distances must give the four sides and two diagonals of a Euclidean unit square. Arbitrarily accurate simultaneous approximations suffice. [Filling the square](../ZilberPink/Spectrum/Curvature/Rectangle.lean) uses a weighted quadrilateral inequality. Rescaling around the center gives the whole plane.

**The square test is open here.** The reduction follows [*Arithmetic tensor geometry*, Proposition 5.7](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1235-L1290). That preprint gives rational flat existence in Theorem 5.8. By field independence it suffices to approximate the six square distances with rescaled modular spectral points over the rationals. Equivalently, the four-leg comparison below must fail. The formalization has yet to construct those approximations or to identify planar widths with half the perimeter of the convex hull.

### One comparison on four legs

There is also a characterization without quantifying over spectral points. Write $e_{ij}$ for a binary wire in the four-leg semiring and define

$$
X=(e_{02}e_{13})^5,\qquad
Y=(e_{01}e_{23})^5+(e_{03}e_{21})^5.
$$

The plus sign denotes direct sum. [A modular plane exists if and only if $X\not\preceq Y$](../ZilberPink/Spectrum/WireCriterion.lean). The arrays are fixed, but the blocked comparison still ranges over arbitrarily high powers and precision. By [field independence](../ZilberPink/Spectrum/FieldExtension.lean), testing these two tensors over the rationals suffices for every number field. **Failure of the rational comparison remains unproved here.** The preprint uses the plane in [OpenAI, *Arithmetic tensor geometry*, Theorem 5.8](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1279-L1285).

On the unit square the scale is at most $2+\sqrt2<4$. The excess of the sum of diagonal lengths over the sum of two sides is $2\sqrt2-2>4/5$. Thus each of the two terms of $Y$ has value less than half the value of $X$. Conversely, failure of comparison supplies a separating spectral point. Its distances violate the four-point condition for a tree. [Projection onto a segment](../ZilberPink/Spectrum/Curvature/Projection.lean) and rescaling give two rays spanning a sector with positive Gram determinant. It contains a Euclidean square. This characterization uses the preceding extension, curvature and spectral duality results.

### The crossing argument

The sources are [Claude (Anthropic), Appendix B](https://hexagonmath.org/pdf/2610.00577v1#page=32) for the crossing construction, [K. Khoruzhii](https://lemmata.iol.berlin/crossing-decomposition) for integral fermionic operators and [OpenAI, *Euclidean geometry*, Theorem 4.1 and §4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex) for shifted crossing and curvature.

- [The integer crossing identity](../ZilberPink/Spectrum/Crossing/Identity.lean) gives two factorizations through different cuts. Lean uses a finite cutoff, energy differences and the [leading coefficient](../ZilberPink/Spectrum/Crossing/Leading.lean). Finite differences isolate the required rows. This avoids an infinite formal series and inversion of an entire matrix of minors.
- [State counts](../ZilberPink/Spectrum/Crossing/States.lean) use doubled energy $\sum_{i\in I}(2i+1)$. Interleaving $k$ states in two opposite orders gives $D(n)^k\le 2D(k^2 n)$. Together with $\log D(n)\le 4\sqrt n$ this yields $\log D(n)/\sqrt n\to c>0$. The [growth rates](../ZilberPink/Spectrum/Crossing/Rates.lean) concern factorization sizes. They give upper bounds on ranks and require no explicit value of $c$.
- [The distance inequality](../ZilberPink/Spectrum/Crossing/Distance.lean) holds over every field. On the seminorm of a sector, a [maximum on a quarter circle](../ZilberPink/Spectrum/Curvature/Norms.lean) gives the parallelogram identity directly, even without differentiability. [At the midpoint](../ZilberPink/Spectrum/Curvature/Rays.lean) take a limit of rescaled distances. The triangle inequality for opposite rays at all positive integer multiples yields the squared midpoint bound.

## Geometric costs of matrix sectors

[The constant-matrix argument in the manuscript](../../main.tex#L5779-L5900) follows [OpenAI, *Adelic comparison*, §H9b](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L16021-L16243). Fix a matrix over a number field. At one complex embedding it must have $q$ identity pivot blocks of dimension $d$. Fix a factorization of the ordinary column index and **assume** a modular family with nonnegative widths realizing Euclidean distances.

1. [Distributed column indices](../ZilberPink/Spectrum/Cloud.lean) recover the complex matrix sector at each embedding when all flag words agree. Other entries vanish. A sector is nonzero precisely when its arithmetic tensor is nonzero.
2. [The pivot restriction](../ZilberPink/Spectrum/GeometricBounds.lean) extracts $m$ copies of a [product of wires](../ZilberPink/Spectrum/Star.lean), where $m$ counts pivot words of length $p$ with the chosen multiplicities. At hub distance $a>0$ the per-copy lower bound is $a(\log d+(\log m)/p)$.
3. [Sectors of fixed length](../ZilberPink/Spectrum/CountLimit.lean) give the same geometric center as in the manuscript. A product of sectors is a restriction of the sector with the sum of their counts. Scores add. The suprema at length $p$ converge as $p\to\infty$ to the supremum over all lengths. Subtracting the hub cost $a\log(qd)$ and then taking $a\to\infty$ gives a finite limit.
4. [Displacement](../ZilberPink/Spectrum/Displacement.lean) moves the ordinary legs while leaving the flags fixed. Its cost per copy is at most $2g\log d$. After translation, only the flags need to move relative to the configuration at $a+2g$. Their cost is at most $g(\log q+|\kappa|\log l)$ for $l$ flags at each of the $|\kappa|$ cloud legs.

The geometric and [local bounds](LOCAL-PRICES.md#stationary-prices) hold for the same placements. On a minimal modular plane over a totally complex number field with rational place normalization, they imply the [mean error estimate](TRACE.md#mean-absolute-error-of-a-constant-matrix-test). The sector calculation concerns constant matrices. It does not treat the Puiseux expansions in §H9b.

## Limits and checks

The square **existence** test above remains open in Lean. Given a minimal modular plane over a totally complex number field, Lean proves [the square estimates used for height exclusion](LOCAL-PRICES.md#a-discrete-proof-on-the-square) and the height bound itself. The same hypothesis suffices for a [stationary law](LOCAL-PRICES.md#stationary-prices). The comparison of two sets of embeddings in Lemma 2.2 remains open here. The arithmetic bounds on isolated Hodge points are [separate open problems](MOVING-POINTS.md#which-systems-remain).

From `lean/`, build the main results with

```sh
lake build ZilberPink.Spectrum.Duality ZilberPink.Spectrum.Coupling ZilberPink.Spectrum.WireCriterion
lake build ZilberPink.Spectrum.CountLimit ZilberPink.Spectrum.Displacement
```

The namespace is `ZilberPink.Spectrum`. Inspect the quantified hypotheses with `#check` and the kernel axioms with `#print axioms`. The [project checks](../README.md#run-the-checks) do both.
