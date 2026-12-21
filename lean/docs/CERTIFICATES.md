# Three open statements in a Lean reduction of Zilber–Pink

The [remaining ordinary trace tests](SPECTRA.md#ordinary-conjugate-spectra-for-permuted-three-dimensional-ideals) involve primitive moving systems with no rational simple ideal of dimension three. In rank six any remaining system has a real quadratic multiplier. The other possible ranks are at least eight.

[ZilberPinkCertificates.lean](../ZilberPink/ZilberPinkCertificates.lean) is the entry point. It gives a short conditional theorem whose conclusion is the [universal analytic conjecture](../ZilberPink/AnalyticZilberPink.lean) in the project’s coordinates. **There is no unconditional Lean proof of that conjecture here.** A parameter to a theorem can carry an entire unproved mathematical assertion even when the theorem passes the axiom audit.

For another route see [the two-fiber lower bound](POINTS.md#two-fibers-suffice-for-the-open-growth-tests). [Lean proves its equivalence to the analytic conjecture](../ZilberPink/ZilberPinkPairs.lean) without assuming any of the three hypotheses below. The lower bound itself remains open.

Write $a(Y)$ for the dimension of the generic Hodge orbit of $Y$. The defect used in the optimality arguments is $a(Y)-\dim Y$. A strict drop inside $Y$ is a subvariety with smaller defect than $Y$. A point is **arithmetic** when the singleton it defines is defined over $\overline{\mathbb Q}$.

| Open hypothesis | What needs to be shown |
|---|---|
| [`CertificateTest`](../ZilberPink/CoefficientMotionConclusion.lean) | On each complex punctured line, every normalized logarithmic equation of an integral variation of rank at least three has the finite rank certificate described below. |
| [`ArithmeticWitness`](../ZilberPink/RationalSweepWitness.lean) | Test whole rational principal affine opens with an embedded weight-one variation. At every arithmetic point that is a strict drop, find one nonzero integral Hodge tensor that ceases to be Hodge arbitrarily nearby. Its format must be on the prescribed finite list and its self-pairing uniformly bounded for the system. |
| [`MovingComparison LossDirections`](../ZilberPink/PointWitnessLie.lean) | For the [specified weight-zero systems](../ZilberPink/CMSweepMoving.lean) and each complex input of full period rank, bound one nonzero integral Hodge tensor that changes along the input at the isolated transcendental drops described below. |

The first hypothesis allows passage to arbitrary complex bases. Given it, Zilber–Pink is **equivalent** to the last two hypotheses together. Their conjunction is unconditionally equivalent to [`RationalPointTest`](POINTS.md). No implication from Zilber–Pink to the first hypothesis is claimed. The conclusion for all supplied dominant algebraic period images follows. To require the existence of such images at every level, the last theorem in the entry file also assumes [`AlgebraicPeriodModels`](../ZilberPink/AlgebraicZilberPink.lean). The period-image theorem of [Bakker, Brunebarbe and Tsimerman](https://arxiv.org/pdf/1811.12230#page=1) is not imported as an axiom.

## Which transcendental points are tested?

On an input $Y$ of full period rank, write $Z^{\rm ar}$ for the smallest subvariety defined over the algebraic numbers containing $Z$. A tested point $x$ must be transcendental and maximal by inclusion among strict drops inside $Y$. It must also satisfy

$$
a(Y^{\rm ar})-a(\{x\}^{\rm ar}) < a(Y)-a(\{x\}).
$$

The tensor requirement only applies where $Y$ admits an immersed plot of full dimension. The Lie algebra of the generic Hodge group of the germ must move the complex line spanned by the tensor. A finite list of formats and one self-pairing bound must work at all tested points of this input. The list and bound may depend on $Y$ and the variation. See the [point reductions and bounded-locus argument](POINTS.md#separating-arithmetic-point-drops-from-transcendental-losses).

## What certifies the trace test for one equation?

Write the normalized equation as $U'=(N/\Delta)U$, with $\Delta=\prod_{p\in P}(z-p)$ and $N$ a polynomial matrix. Keep just the $n$ coefficient slots of $\Delta,N$ in the prescribed degree ranges. Call this tuple $w$. The starting comparison with the integral Betti frame is excluded from the tuple.

1. Exhibit at most $n$ polynomials over $\overline{\mathbb Q}$ vanishing at $w$. Let $J$ be their Jacobian at $w$.
2. Form the [rectangular matrix](../ZilberPink/CoefficientMotionMatrix.lean) of
   $$L(Q)=\Delta Q'-\Delta' Q-[N,Q]$$
   on the allowed polynomial corrections. For a coefficient variation $v=(\delta\Delta,\delta N)$ form $R(v)=\Delta\,\delta N-\delta\Delta\,N$.
3. Check that adjoining the responses to a basis of $\ker J$ does not increase the rank of $L$. Lean uses $\dim(\operatorname{im}L+R(\ker J))=\dim(\operatorname{im}L)$, so no choice of basis enters the statement. Extra frame slots in the ambient vector space contribute zero to the Jacobian and the response.

Any valid list that passes suffices. One need not prove it generates all relations. For necessity, [`finite_tangent_equations`](../ZilberPink/ZOTangent.lean) selects relations whose differentials determine the whole tangent space. [`integral_iff_certificate`](../ZilberPink/CoefficientMotionConclusion.lean) identifies existence of a passing list with **integral traces on every ordinary loop of every coefficient conjugate**. It gives no bound on polynomial degrees or coefficient heights and no algorithm for finding exact relations from numerical data. [Another equivalent test](../ZilberPink/CoefficientMotionTest.lean) uses all field derivations of $\mathbb C$ over $\overline{\mathbb Q}$, applied only to the equation coefficients.

[The rank-two proof](SPECTRA.md) establishes existence unconditionally in ranks zero through two, including transcendental punctures. It also gives a criterion for higher-rank systems built from ones that pass. See [MOTION.md](MOTION.md) for the analytic propagation behind the certificate and the distinction between ordinary and profinite comparison.

## An integer identity and a finite test

The [integer criterion](../ZilberPink/IntegerCertificateEquivalence.lean) needs only the prime ideal $I$ of integer polynomial relations of $w$ and the profile and pole count specifying the matrix sizes. In the ring $\mathbb Z[X_1,\ldots,X_n]$, form $L,R$ with the indeterminates as coefficients. Give $n$ polynomials $g_i\in I$ (zeros are allowed), a polynomial $c\notin I$, and two polynomial matrices $X,Y$. Check

$$
LX+YJ_g-cR=0\pmod I.
$$

Here $J_g$ is the Jacobian of the $g_i$, with zero columns in any additional frame slots. The existence of this identity is equivalent to the trace test for one normalized equation realizing an integral variation. The [proof](../ZilberPink/IntegerRelationsTangent.lean) uses an independent subset of the coefficients and simple roots of integer polynomial relations to recover the full tangent space. [Linear projection](../ZilberPink/IntegerCertificateProjection.lean) descends the matrix identity to the field generated by the coefficients, after which a common denominator can be cleared.

**If generators of $I$ are given**, the [minor test](../ZilberPink/IntegerCertificateFinite.lean) requires no search for $X,Y,c,g$. Let $J$ now be the Jacobian of **all the given generators**. For each $k$ from zero through the common width, test whether some $k$-rowed square minor lies outside $I$. The answers for these two matrices must agree at every $k$.

$$
\begin{pmatrix}J&0\\ R&L\end{pmatrix}
\qquad
\begin{pmatrix}J&0\\ 0&L\end{pmatrix}.
$$

By the [product rule](../ZilberPink/IntegerCertificateGenerators.lean) the kernel of $J$ tests all directions. In the [block calculation](../ZilberPink/IntegerCertificateBlock.lean), inserting $R$ leaves the vertical part of the kernel unchanged. Equality of the two ranks holds precisely when the new kernel still projects onto all of $\ker J$. This is the required correction property. [Nonvanishing minors](../ZilberPink/IntegerCertificateMinors.lean) detect both ranks.

[The universal trace test](../ZilberPink/IntegerCertificateCode.lean) amounts to asking this for a countable set of triples of profile, pole count and ideal. The triples are selected from [actual variations on real punctured lines](SPECTRA.md#real-punctures-and-finitely-many-tests-across-all-ranks). **It is open whether every eligible triple passes.** Neither the selection of eligible triples nor the recovery of all exact relations from analytic data is an algorithm in this library. The finite test is a proposition using ideal membership.

## Specialization, even at a collision

An identity above still works after enlarging $I$ if $c$ [stays outside the ideal](../ZilberPink/IntegerCertificateOpen.lean). There is a stronger [analytic conclusion](../ZilberPink/SpectraSpecialBare.lean) when **all relations with algebraic coefficients** are preserved. Starting with a certified realized equation, every such specialization of its denominator and numerator has integral conjugate spectra. The denominator may acquire multiple roots. The target punctures must include every root. There is no requirement of a Hodge realization, squarefreeness, or a surviving denominator $c$ at the target.

[Density of simultaneous arithmetic conjugates](../ZilberPink/TupleOrbitClosure.lean) applies even at a singular point. Each fixed loop in the target avoids the roots uniformly on its compact image, so the [same path](../ZilberPink/SpectraSpecialPath.lean) can be used in nearby conjugate equations. Its holomorphic trace takes values in the [closed set of integers](../ZilberPink/SpectraSpecialLimit.lean) on those conjugates. The limit and all its conjugates therefore have integral traces. This argument does not transport the Betti lattice or the filtration.

## Inspect the hypotheses in Lean

From the `lean` directory, build the module with `lake build ZilberPink.ZilberPinkCertificates`. These commands can then be used in a file checked with `lake env lean`.

```lean
import ZilberPink.ZilberPinkCertificates

#print ZilberPink.Coordinates.analyticZilberPink_of_certificates
#print axioms ZilberPink.Coordinates.analyticZilberPink_of_certificates
```

The first command displays the mathematical premises. The second displays the logical axioms. Both matter.
