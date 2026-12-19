# A point test equivalent to the integral conjecture

**Open.** The kernel checks the equivalence [analyticZilberPink_iff_polynomial](ZilberPink/PolynomialZilberPink.lean). Neither side has been proved here. The [left side](ZilberPink/AnalyticZilberPink.lean) uses the integral lattice sheaf and the reduced analytic function sheaves on period closures in the coordinate models. See the [comparison with conventional formulations](SCOPE.md#comparison-still-needed).

## What would suffice

Let $B=\{t\in\mathbb C^d:P(t)\ne0\}$ for a nonzero polynomial $P$ with arbitrary complex coefficients. Consider a polarizable integral pure variation $W$ of weight zero on $B$. Write $a(B)$ for its generic Mumford–Tate orbit dimension and $a(x)$ for the fiber orbit dimension. It suffices to test systems with all three properties below.

1. The period map has generic rank $d$ and $0<d<a(B)$.
2. At a chosen base point the Lie algebra of algebraic monodromy equals the Lie algebra of the generic Mumford–Tate group.
3. At each point the monodromy Lie algebra has dimension equal to the lattice rank, which is at least four.

The remaining assertion asks for a **single nonzero polynomial** $Q\in\mathbb C[t_1,\ldots,t_d]$ for each such system, satisfying

$$
a(x)+d<a(B) \quad\Longrightarrow\quad Q(x)=0 \qquad (x\in B).
$$

There is no uniform bound on the degree or height. This is [equivalent](ZilberPink/AffinePointPolynomial.lean) to Zariski non-density of the indicated set. The test includes points lying on larger special subvarieties. It imposes no isolatedness, specialness or optimality condition on the singleton. The [equivalence](ZilberPink/PointZilberPink.lean) quantifies over **all** dimensions and ranks. Results for one system or for curves alone do not give this implication.

## How the reduction works

**Finite projection.** On a nonempty open of a smooth base, [Noether normalization](https://stacks.math.columbia.edu/tag/00OY) gives a [finite covering](ZilberPink/AffinePrincipalProjection.lean) of an affine complement. The direct image is the sum over its sheets. On pulling back, [one marked sheet](ZilberPink/DirectImageQuotient.lean) gives a local rational Hodge quotient onto the original variation. The marking can change on overlaps. The quotient bounds the loss of orbit dimension and [preserves generic immersivity](ZilberPink/AffinePrincipalImmersion.lean). The rank may increase.

**Fixed structures.** Split the adjoint into moving and fixed parts. Suppose points with a strict drop for the joint system meet every nonempty open. In an $n$-fold product, retain just **one** copy of the fixed fiber, shared by all slots. Successive [quotient comparisons](ZilberPink/ProductOrbitDrop.lean) imply that every nonempty open meets a tuple with a defect drop of at least $n$. There is no assumption of independence between the Hodge groups at the selected points. Removing the constant costs at most its orbit dimension. Take $n$ larger than that dimension. This contradicts the [point bound on the moving power](ZilberPink/PointUnfreeze.lean). The independent product bases are [again affine complements](ZilberPink/AffinePowerPoint.lean) with the required period and Lie dimensions. The same argument [works for subvarieties](ZilberPink/ProductUnfreeze.lean).

**Slicing.** Write $e(Y)=a(Y)-\dim Y$. A positive-dimensional $Y$ with $e(Y)<e(B)$ varies along at least one coordinate. If such subvarieties sweep a dense set, one coordinate already has this property. The [slice lemma](ZilberPink/GenericSliceDensity.lean) gives density on all but countably many fibers. To prove it, parameterize closed subsets by [countably many families](ZilberPink/GenericSliceFamilies.lean) with arbitrary complex coefficients. A failure of density on a fiber has a witness in some family. Infinitely many parameter values in a single family would give a varying irreducible component of the witness closure. [Propagate](ZilberPink/SliceDominance.lean) the vanishing equation first in this component, then from the swept set to the whole base. The equation would vanish at the very point witnessing failure.

Choose a [fiber component](ZilberPink/GenericSlicePeriod.lean) of smaller dimension, generically immersive, with the same generic orbit dimension. Cutting a bad $Y$ by the coordinate costs at most one dimension. The [strict drop survives](ZilberPink/GenericSliceDrops.lean) on the component away from the other components. Apply induction to a smooth piece of that component. Together with the point bound this [excludes all strict drops on one open](ZilberPink/PointSliceCoordinates.lean). The [numerical non-density reduction](NONDENSITY.md) then handles both clauses of the fixed-level conjecture.

[Pila and Scanlon, Remark 4.5](https://math.berkeley.edu/~scanlon/papers/edZP.pdf#page=11) describe the strategy of passing to unlikely points by very general linear sections. [Daw and Ren, Theorem 8.3](https://arxiv.org/pdf/1703.08967#page=23) and [Barroero and Dill, Theorems 11.1 and 12.4](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-barroero-dill-FINAL.pdf) give related reductions involving optimal singletons under different hypotheses. [Pink, Theorem 3.3](https://people.math.ethz.ch/~pink/ftp/AOMMML.pdf) uses a fixed point in a product. These are precedents for parts of the strategy. The Lean statements above specify the exact implications checked here.

## What can be reduced to rational coefficients?

The countable exceptional set of slices could contain *every* algebraic parameter. For example, enumerate the algebraic numbers as $b_1,b_2,\ldots$ and take in the affine plane the union of graphs of the polynomials $\prod_{j=1}^n(t-b_j)$ for $n\ge1$. The graphs are infinitely many distinct irreducible curves, so their union is Zariski dense. Its fiber at each $b_j$ is finite. Thus the slicing proof cannot require an algebraic parameter on grounds of countability alone.

There is a **separate** reduction to rational coefficients. [RationalWholeTest](ZilberPink/AffineRationalTest.lean) asks for finiteness of the optima for $e$ on the **whole** affine complement of each nonzero rational polynomial, for every weight-zero variation, including systems with fixed parts. These optima can have any dimension. The polynomial defines the base. The variation need not descend to the rationals.

Lean proves that this test is [equivalent](ZilberPink/AffineArithmeticConclusion.lean) to finiteness of optima on all complex closed inputs of every smooth model stable over the algebraic numbers, with arbitrary weight. The [finite covering](ZilberPink/FiniteOpenOptima.lean) preserves dimensions and every component above an irreducible input dominates it. The arithmetic projection can be restricted to the complement of a [nonzero rational multiple](ZilberPink/AffineRationalMultiple.lean) of its defining polynomial. The omitted part of the source is still defined over the algebraic numbers. [Induction](ZilberPink/ArithmeticWholeInduction.lean) controls arithmetic closed inputs. Applying the result to incidence families on [powers](POWERS.md) recovers arbitrary complex closed inputs. This argument does not assert that their optima descend.

**Both inputs to [analyticZilberPink_of_affine](ZilberPink/AffineArithmeticRealization.lean) are open.** They are the rational test and a [realization on a finite cover](ZilberPink/MRCover.lean) of each remaining moving system on a complex affine complement. The latter requires a genuine polarized variation on a stable target and a comparison of loop representations. A trace estimate alone does not supply its horizontal filtration.

## The thrice-punctured sphere

For the period-dimension-at-most-one part over stable bases a [single arithmetic curve](CURVES.md#one-arithmetic-base-for-period-dimension-at-most-one) suffices. The reduction uses the polynomial construction in [Belyĭ, Theorem 1](https://www.mathnet.ru/eng/sm633), and includes a [cubic example](ZilberPink/BelyiWitness.lean) with a strict point drop. The arithmetic curve test itself is open.
