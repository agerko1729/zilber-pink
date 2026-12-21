# Zilber–Pink and denominators of Hodge projectors

**Open in general.** [The main Lean theorems](../ZilberPink/ZilberPinkProjectors.lean) show that a single uniform bound is necessary and sufficient for the analytic conjecture. For the algebraic statement one also needs [the existence of algebraic period images](SHEAVES.md#algebraic-period-factorizations). Neither missing result is declared as an axiom. [Inspect the main estimate and theorem types](../CheckBKU.lean) and [audit all transitive axioms](../Audit.lean).

## The estimate

Work on a nonempty principal open $B$ of $\mathbb C^d$ with $d>0$. Test polarized integral pure variations $V$ of weight zero and rank $r\ge 4$ with period dimension $d$. The [monodromy conditions](../ZilberPink/PointExcessRational.lean) require equality of the monodromy and generic Hodge Lie algebras, monodromy Lie dimension $r$ and no monodromy invariants in the sense specified there.

Let $a(x)$ be the Hodge orbit dimension at $x$. In an integral marking let $A_x$ act by $p-q$ on the Hodge summand of type $(p,q)$. Write $F_x$ for the subspace of matrices preserving the Hodge filtration.

The [open estimate](../ZilberPink/GradingProjectorUniform.lean) asks for an integer $N$ for this system. **At every point** $x$, there must be a complex subspace $R$ of the $r\times r$ matrices with the following properties.

1. $R$ is defined over $\mathbb Q$, closed under brackets and contains $A_x$.
2. Its filtered rank $\dim R-\dim(R\cap F_x)$ is at most $a(x)+d$.
3. The rational orthogonal projector onto $R$ for the induced polarization on $\operatorname{End}(V_x)$ becomes integral on multiplying by a nonzero integer of absolute value at most $N$.

The projector acts on $r^2$ coordinates. The choice of $R$ may vary with $x$. The estimate bounds its projector’s denominator, with no bound on the sizes of the integral entries. The [definition of a certificate](../ZilberPink/GradingProjectorCert.lean) includes the range and symmetry conditions. Allowing $N$ to depend on $x$, the smallest possible filtered rank is [exactly $a(x)$](../ZilberPink/GradingProjectorBound.lean).

## Why the estimate suffices

If $a(x)<a(B)-d$, the certified rank is strictly less than $a(B)$. The Hodge group at $x$ [normalizes $R$](../ZilberPink/GradingLieNormalizer.lean). The polarization is nondegenerate on this Hodge subspace, so the [orthogonal projector](../ZilberPink/GradingProjector.lean) exists. It commutes with the Hodge torus on the endomorphism space. Clearing its denominator by $n$ gives an integral Hodge vector in $\operatorname{End}(\operatorname{End}(V_x))$. Its [self-pairing](../ZilberPink/GradingProjectorTrace.lean) is $n^2\dim R\le N^2r^2$.

[The flat vector ceases to be Hodge](../ZilberPink/GradingProjectorDrop.lean) somewhere in every neighborhood of $x$. Otherwise a nearby generic group would normalize $R$. Its infinitesimal action modulo the flag stabilizer at $x$ would then be realized in $R$, contradicting the rank inequality. The argument works on any irreducible closed input, even at a singular point. Applying the library’s [bounded Hodge locus theorem](POINTS.md#a-single-tensor-that-changes-on-the-input), based on [Cattani, Deligne and Kaplan](https://arxiv.org/abs/alg-geom/9402009), confines all such points to a proper closed subset. The [point excess reduction](../ZilberPink/PointExcessComplex.lean) then gives analytic Zilber–Pink.

## Why it is necessary

The analytic conjecture implies finiteness of optima for source defect $a(Z)-\dim Z$. Each singleton lies in one such optimum $Z$ of no greater defect, so $a(Z)\le a(x)+\dim Z$. [Transporting the generic Lie space of $Z$](../ZilberPink/GradingProjectorMarkCert.lean) supplies projectors of filtered rank $a(Z)$ with one common denominator on all of $Z$. The transport uses integral isometries, even to nongeneric points. [Take a maximum over the finite set](../ZilberPink/GradingProjectorOptima.lean) and use $\dim Z\le d$.

This argument supplies the estimate unconditionally for systems already known to have finitely many optima. By itself it gives no uniform bound over infinitely many potential optima.

## Calculating orbit ranks

The [two-fiber formulation](POINTS.md#two-fibers-suffice-for-the-open-growth-tests) admits a description entirely in terms of the grading matrices at the sampled fibers. For any matrix $A$ of size $r$, take the rational linear relations on its entries. In the space of complex matrices let $R_0$ be their common nullspace. [It is the complex span](../ZilberPink/GradingLieRows.lean) of all images of $A$ under field automorphisms of $\mathbb C$. A basis of at most $r^2$ rational rows suffices. **No procedure for finding the complete basis from numerical period data is supplied.**

At each step adjoin the span of the commutators of elements of the current space with one another. [After $r^2$ steps](../ZilberPink/GradingLieHull.lean) the resulting space $R_A$ is closed under brackets. Define $m(A)$ as the complex rank on $R_A$ of the map $T\mapsto AT-TA$. When $A=A_x$ we have

$$
m(A_x)=2a(x).
$$

Indeed $R_A$ lies in the point Lie algebra, and the latter normalizes $R_A$. The [images under the grading commutator](../ZilberPink/GradingLieConjugates.lean) coincide. On the full Lie algebra, [complex conjugation](../ZilberPink/GradingOrbit.lean) exchanges the strictly raising and lowering directions. Their sum has dimension twice the filtered rank.

For every $z\in B$ and every Zariski dense $S\subseteq B$, the [open matrix test](../ZilberPink/GradingLiePair.lean) asks for $x,y\in S$ with

$$
m(A_z)+m(A_x)\ \le\ m(\operatorname{diag}(A_x,A_y))+2d.
$$

For the block matrix use **all rational relations**, including relations between the two blocks. The matrix size in this calculation is $2r$. Lean proves that the matrix test and the denominator estimate are equivalent when tested universally on the indicated systems.

## Alternative using rational opens

[Two denominator bounds](../ZilberPink/GradingProjectorRational.lean) together are equivalent to the [rational point test](POINTS.md). They count only the points with a specified excess and certify rank strictly below $a(Y)$ on the input $Y$. The first concerns arithmetic points of the whole base. The second tests points with [simultaneous excess on the input and on the point’s own arithmetic closure](POINTS.md#exceptional-points-on-their-own-arithmetic-envelopes). To use this route for arbitrary complex bases it suffices to assume the [remaining ordinary trace certificates](SPECTRA.md#ordinary-conjugate-traces-in-rank-three). These three assertions remain open.

## Comparing the denominator with Hodge height

Fix a smooth irreducible model and a variation $V$ of rank $r$. On an irreducible closed subvariety $Y$, choose any point of maximal Hodge group dimension. Project $\operatorname{End}(V)$ orthogonally for the induced polarization onto the **entire Lie algebra** of that point group. Write $D(Y)$ for the least positive integer clearing this projector in the integral marking. [Every such choice gives the same minimum](../ZilberPink/RationalAdvanceMax.lean). [Integral transport](../ZilberPink/RationalAdvancePath.lean) supplies a projector of filtered rank exactly $a(Y)$ at every point of $Y$, with the same clearing integer. The transported space can exceed the point Lie algebra there.

Let $H(Y)$ be the [intrinsic height](../ZilberPink/AATHeight.lean), the least $H\ge2$ allowing integral bases with self-pairings at most $H^2$ in the [specified Hodge tensor spaces](../ZilberPink/AATFormats.lean) at a maximal point. Suppose the model is stable over the algebraic numbers. Let $Z\subseteq Y$ be any irreducible closed subvariety defined over those numbers, with [chart cost](../ZilberPink/ZLCut.lean) $b$. Then [one exponent](../ZilberPink/RationalAdvanceSite.lean) $n$ and [another](../ZilberPink/RationalAdvanceEstimate.lean) $m$, depending only on the model and $V$, give

$$
D(Y)\le(2+b+H(Y))^n,\qquad H(Y)\le(2+b+D(Y))^m.
$$

One can take $Z$ to be a single arithmetic point. No equations for $Y$ over the algebraic numbers are required. If $Y$ meets a [fixed classically compact set](../ZilberPink/RationalAdvanceCompact.lean), both inequalities hold with $b=0$ and exponents allowed to depend on that set, without any arithmetic hypothesis on the model.

The [Gram determinant](../ZilberPink/RationalAdvanceGram.lean) of independent integral spanning columns for a cleared form is a nonzero clearing integer. Its [bound](../ZilberPink/RationalAdvanceSize.lean) has degree at most $2r^2$ in the entry bound for the [Lie generators](../ZilberPink/RationalAdvanceMark.lean). In reverse, the [columns of the cleared projector](../ZilberPink/RationalAdvanceColumn.lean) span the Lie space. Their entries are bounded by $C\,U D(Y)$ when the diagonal of the Weil metric on $\operatorname{End}(\operatorname{End}(V))$ is bounded by $U\ge1$ in a fixed marking at a [compatible sample](../ZilberPink/RationalAdvanceMetric.lean). [Sampling on $Z$](../ZilberPink/RationalAdvanceSector.lean) makes $U$ polynomial in $2+b$. The sample may have extra Hodge tensors.

## Consequences for the estimates in §8.2

A sequence $h$ is subpower in a growing scale $u$ if for every natural $k$, $h^k\le u$ eventually along the specified filter. With subpower chart cost the two sizes above are [simultaneously subpower](../ZilberPink/RationalAdvanceEstimate.lean). There is also a [prescribed-marking version](../ZilberPink/RationalAdvanceFixed.lean). Given subpower control of the second endomorphism metric at compatible samples, subpower clearing integers are equivalent to subpower basis entry bounds in each fixed tensor format.

At chart budget $k$, a bound $2^{h(k)}$ for one size transfers to the other with exponent at most $N(\lfloor\log_2 k\rfloor+3+h(k))$. This preserves the [point-witness condition](../ZilberPink/RationalAdvanceWitness.lean), even for witnesses of unknown field of definition. At [single points](../ZilberPink/RationalAdvancePoints.lean), subpower bit bounds for the native Lie projector are equivalent to the marked tensor basis bit test.

[The manuscript, §8.2](../../main.tex#L5022-L5034), uses projective degree, Chow field degree and logarithmic Chow height. Lean uses a component of chart equations with [individual degree, coefficient field and logarithmic height bounds](../ZilberPink/HeightTests.lean). The comparison does **not** prove the [absolute size estimate used at the end of §8.2](../../main.tex#L5212-L5225), based on [EZP, Theorem 7.6(i)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L2831-L2862). Both costs could grow together. The [conditional finiteness theorem](../ZilberPink/RationalAdvanceWitness.lean) retains the denominator witness, jet and escape estimates. The [uniform projector test](../ZilberPink/GradingProjectorUniform.lean) allows other subspaces and slack in filtered rank. A clearing integer for such a subspace alone gives no bound here for the full Lie algebra.
