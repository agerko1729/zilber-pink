# Algebraic period models and finiteness in modular examples

See also [prescribed Hecke classes, constant elliptic factors and modular Mordell–Lang](MODULAR-ORBITS.md).

[André–Oort in every finite power](ANDRE-OORT.md) includes the simultaneous CM cases below and gives a criterion for Hodge specialness by Hecke and CM equations.

The results below are unconditional within the indicated classes. The [universal theorem](../THEOREM.md) still requires the projector estimate. The two kinds of finiteness here are different. A finite covering of special subvarieties can contain infinitely many individual points. Finiteness of *all* simultaneous complex multiplication (CM) tuples is only claimed under the indicated boundary conditions.

## Every prescribed level in rank at most two

[`BKU.rank_le_two`](../ZilberPink/BKUAlgebraicCases.lean) gives a dominant algebraic period model at every prescribed admissible arithmetic level in rank at most two. The atypical family is empty for **every** such dominant model. The same file proves emptiness for rank three when a model is supplied, and for the analytic formulation without a model.

[Construction](../ZilberPink/BBTIndexRankTwo.lean) · [Criterion for one-dimensional quotients](../ZilberPink/BBTIndexEmbedding.lean)

In positive period dimension, an integral presentation followed by the elliptic change of frame identifies the chosen quotient with the quotient for a finite-index subgroup of the full modular group. The j-projection there is proper, finite and open, and locally injective away from 0 and 1728. Pullback to the original quotient preserves holomorphicity.

More generally `Variation.exists_factor_of_projection` applies in arbitrary rank when the generic domain dimension is one and its quotient admits a finite proper open holomorphic map to the affine line, locally injective away from finitely many values. Finite-cover separators of polynomial growth give global functions separating ordinary sheets. Near a branch value, traces of local functions extend holomorphically. Solving a Vandermonde system expresses each such function with meromorphic coefficients in the base variable. Keeping the principal parts and constant terms gives controlled global functions that interpolate each missing fiber and recover the embedding chart germs. The norm equations show that the range of the resulting affine embedding is algebraic. Closed period fibers and growth relative to the projection give regular pullbacks of its coordinates. The factor uses the reduced Zariski closure of the regular image, with both local holomorphic extension identities.

This settles the period-model existence requirement in ranks at most two. A one-dimensional domain alone does not imply the projection hypothesis used here. In particular, the argument requires more for compact domain quotients and gives no arbitrary-rank construction.

## Explicit models at full modular levels

On any smooth irreducible coordinate base, every rank-two variation at positive period dimension has a dominant reduced algebraic period factor through the affine line at the full modular level. This holds in arbitrary weight and with either order of the Hodge labels. The identification with the j-line uses an integral change of orientation, a Tate shift and a column permutation. Both directions preserve the specified holomorphic germs, including at elliptic stabilizers. The algebraic atypical family there is empty. In period dimension zero the point factor works at every domain level.

For two upper half-plane atlases on the same smooth base whose direct sum has generic domain dimension two, the ordered full modular product is an arithmetic level. The pair of j-functions is regular. Restricting the algebraic factor to its reduced image closure gives a dominant model. The image may have smaller dimension or be singular.

The regularity argument applies to any locally holomorphic scalar function on a smooth irreducible coordinate base whose fibers are Zariski closed. A prior disk criterion yields a closed graph and a generically rational expression. At each point a system of algebraic parameters parametrizes the analytic germ. Taylor approximation and the Krull intersection theorem give divisibility in the algebraic local ring. This removes the apparent poles of the rational expression.

These constructions use specific levels. The ordered square result requires the two labeled atlases and full generic domain dimension. They do not assert general existence of algebraic period models.

See the proofs for [scalar functions](../ZilberPink/BBTExistScalar.lean), [rank two](../ZilberPink/BBTExistRankTwo.lean) and the [ordered square](../ZilberPink/BBTExistPair.lean). For the general mathematical theorem on period images see [Bakker, Brunebarbe and Tsimerman](https://arxiv.org/pdf/1811.12230#page=1).

### Passing to a larger level

Let $\Gamma\le H$ be rational matrix groups and $D$ a set of polarized frames with fixed weight, indices and form. [`DomainQuotient.reduce h D`](../ZilberPink/BBTLevelCoverMap.lean) sends the $\Gamma$-class of a frame to its $H$-class. It is continuous and surjective. Suppose $H$ preserves the form and $D$ contains every frame representing any $H$-class in its image. This holds for the full polarized domain. Then the map is open. If $[H:\Gamma]$ is finite, it is also [closed and proper with finite fibers](../ZilberPink/BBTLevelCoverFinite.lean). The proof uses right coset representatives. No normality assumption is needed.

If $H$ acts integrally, the map is [locally injective](../ZilberPink/BBTLevelCoverLocal.lean) at a frame class whenever every element of the larger stabilizer belongs to $\Gamma$ or fixes every domain flag. Nonzero scalar matrices fix every flag. At finite index the map is a [topological covering](../ZilberPink/BBTLevelCover.lean) over any subset of the larger quotient where this condition holds for every representative.

At every finite-index integral modular level the map to the $j$-line is [finite, open and proper](../ZilberPink/BBTQuasiModular.lean). The only possible branch values are $0$ and $1728$. The proof computes the [derivative in Legendre parameters](../ZilberPink/BBTQuasiBranch.lean) and tests [local injectivity](../ZilberPink/BBTQuasiLocal.lean) on flag classes.

For any such finite projection, take finitely many continuous functions that are analytic in the unbranched charts and grow at most polynomially in the projection. The [joint image together with the projection](../ZilberPink/BBTQuasiRange.lean) is algebraic. To exclude a tuple outside a given fiber, take a polynomial vanishing at all actual tuples on that fiber and nonzero at the proposed tuple. The product of differences of test values over the ordinary sheets gives a polynomial equation. At a branch value [properness forces the test values to tend to zero](../ZilberPink/BBTQuasiLimit.lean) on every sheet, with no continuous labeling of the sheets. Thus the equation still excludes the proposed tuple.

## Special subvarieties in Legendre powers

### Allowing constant coordinates

In [the ordinary Legendre powers](../ZilberPink/HeckeSlicesFinite.lean), special members of any closed input with **at most two constant coordinates** have finitely many maximal members. The count concerns individual slots on the member. The constant values may vary from one member to another. On an irreducible input of source defect at most one, this yields a finite covering by members for all strict drops with at most two constant coordinates.

For a generic orbit rank equal to the number of slots, suppose the input has source defect one and every proper selection of at least three slots has dominant projection. Then `positive_strict_bound` places all positive-dimensional strict drops, with no restriction on constant coordinates, inside a Zariski closed set missing a nonempty open part of the input. This last conclusion is non-density. It does not assert finiteness of maximal members.

The proof [specializes a polynomial](../ZilberPink/HeckeSlicesEquation.lean) in the modular invariants at the constant values of each member. When the ambient projection onto the constant slots is dominant, the slices on which the equation becomes identically zero lie over a proper algebraic subset. On the remaining slices the equation has bounded degree, so the [coefficient-independent estimate](../ZilberPink/HeckeSlicesBound.lean) for the varying slots applies. If the projection onto the constant slots is deficient and has at most two slots, the established two-factor theorem applies there. An independent projection handles smaller ambient orbit ranks. Noetherian induction gives the finiteness statement. For related and stronger effective results on products of modular lines, see [Binyamini, §3, Theorem 4 and Lemma 7](https://arxiv.org/pdf/1809.05302#page=9).

### Finiteness without constant coordinates

Let $A$ be any Zariski closed subset of a power of the Legendre line. A member varies in every slot if no parameter restricts to a constant on it. For the ordinary joint variation, [being special is equivalent to having zero source defect](../ZilberPink/HeckeExcessBound.lean). Among special subvarieties in $A$ varying in every slot, there are [finitely many maximal members](../ZilberPink/HeckeExcessFinite.lean). Thus finitely many of the members cover their union. In particular, on an irreducible input of source defect at most one, finitely many maximal strict drops varying in every slot cover all such drops, in arbitrary codimension. This applies over arbitrary complex coefficients.

There is a [uniform bound in terms of relation degree](../ZilberPink/HeckeExcessUniform.lean). For fixed slot number $k$ and integer $d$, one finite list of proper special subvarieties covers every special member varying in every slot on which some nonzero polynomial of total degree at most $d$ in the individual $j$-invariants vanishes. Each member lies in a single entry of the list. The list is independent of the coefficients of the polynomial. There is no estimate on its size or on the degrees of its entries.

The proof uses a common scalar period. Within any such special member, the points where [every slot matches one prescribed period](../ZilberPink/HeckeExcessDense.lean) are Zariski dense. For a fixed polynomial, [countability of isolated zeros](../ZilberPink/HeckeExcessTrack.lean) allows a choice of period at which each matching tuple satisfying the equation gives an identity of analytic germs. [Legendre differential equations](../ZilberPink/HeckeExcessSystem.lean) give polynomial tests on the initial frames and parameters for this identity. With varying coefficients in a finite-dimensional space, existence of an identity is a [closed rank deficiency condition](../ZilberPink/HeckeExcessUniformSeed.lean).

At a regular point of the Zariski closure of those initial data one can [recover varying complex period transformations](../ZilberPink/HeckeExcessRecover.lean). If their boundary circles are distinct, [modular recurrence](../ZilberPink/HeckeExcessReturn.lean) at a boundary point belonging to just one circle allows its $j$-value to vary freely in the identity. [Induction](../ZilberPink/HeckeExcessIndependent.lean) then contradicts nonvanishing of the polynomial. Some relative transformation therefore preserves the real line. On a holomorphic family one such pair is [locally constant up to scalar](../ZilberPink/HeckeExcessFamily.lean). Centering at original rational data forces a rational match to persist, [excluding full orbit rank](../ZilberPink/HeckeExcessClosure.lean). An independent projection and Noetherian induction finish the proof.

Classical context includes [Pila on André–Oort in powers of the modular line](https://annals.math.princeton.edu/2011/173-3/p11), [Pila and Tsimerman on strongly atypical intersections, Theorem 7.1 and the subsequent remark](https://arxiv.org/pdf/1412.8255#page=12), and [Binyamini on differential equations and effective estimates, §3, Theorem 4 and Lemma 7](https://arxiv.org/pdf/1809.05302#page=9). The argument here does not formalize their full theorems. In particular, varying strict drops of positive defect and unrestricted CM tuples in higher powers are outside this finiteness result.

## Simultaneous CM tuples

### Nonzero product levels

Take any number $k$ of nonconstant univariate polynomials $f_i\in\mathbb C[X]$ and fix $c\in\mathbb C^\times$. [`Boundary.finite_productLevel`](../ZilberPink/BoundaryProductLevel.lean) gives finitely many tuples of simultaneous CM Legendre parameters $u$ satisfying

$$
\prod_i f_i\bigl(j(u_i)\bigr)=c.
$$

Here [`simultaneous`](../ZilberPink/RealCMDirections.lean) tests each parameter for membership in $\mathrm{exceptional}$ and applies $j$ coordinatewise. For any irreducible closed $Y$ in the ordinary Legendre power on which the equation holds and $a(Y)-\dim Y\le1$, `finite_optima_productLevel` proves finiteness of the optima inside $Y$. The coefficients and $c$ can be arbitrary complex numbers. No bound on the size or discriminants of the finite set is asserted.

In a chart inverting coordinate $i$, [reverse the coefficients](../ZilberPink/BoundaryProductEquation.lean) of $f_i$. Its value at zero becomes the nonzero leading coefficient. After [clearing denominators](../ZilberPink/BoundaryProductFlip.lean), the right side vanishes at every coordinate infinity in this chart. Thus a boundary point must lie on one of the [root slices](../ZilberPink/BoundaryProductRoots.lean), all disjoint from the original locus. This verifies [`Boundary.Covered`](../ZilberPink/BoundaryCMCriterion.lean). More generally, `covered_of_lower_product` allows a polynomial right side whose degree in each variable is strictly smaller than the degree of the corresponding factor, on the subset where the right side is nonzero. In `covered_of_directional_products` a separate expression can be used for each direction, with strict inequality needed only in that direction.

For the wider context see [Pila’s André–Oort theorem for products of modular curves](https://annals.math.princeton.edu/2011/173-3/p11). [Bilu, Luca and Pizarro-Madariaga](https://arxiv.org/abs/1410.1806) classify pairs of singular moduli with rational product. The Lean proof here uses the polynomial chart argument and the library’s CM boundary estimates. Neither paper is an assumed theorem.

### From boundary slices to a polynomial identity

Let $A\subseteq\overline{\mathbb Q}^k$ and let $H$ be its complex affine Zariski closure. Suppose a finite family $S$ of slices $x_i=b$ covers the algebraic points of $H\cap\{x_j=0\}$. [`RealCM.Boundary.slice_identity_of_algebraic_points`](../ZilberPink/BoundarySliceIdentity.lean) produces a subfamily $T\subseteq S$ with algebraic constants, an integer $N\ge0$, and $q\in\overline{\mathbb Q}[X_1,\ldots,X_k]$ such that

$$
\left(\prod_{(i,b)\in T}(x_i-b)\right)^N=x_j q(x)
$$

on $A$. The identity holds throughout $H$, so the remaining slices cover the full complex boundary. The version `slice_identity` accepts a cover of that boundary as input. The proof uses [linear functionals on complex coefficients](../ZilberPink/AKTest.lean) and Hilbert’s Nullstellensatz over $\overline{\mathbb Q}$. It gives no size bounds on $N$ or $q$ and requires no complex multiplication hypothesis.

### General conditions at infinity

Let $A\subseteq\mathbb C^k$ be a set of modular invariant tuples. In the chart for $s\subseteq\{1,\ldots,k\}$ first discard tuples with a zero in $s$, then invert the coordinates in $s$. Take the affine Zariski closure of that chart. The boundary in direction $j\in s$ is its slice $y_j=0$.

* [Disjoint slices](../ZilberPink/BoundaryCMCriterion.lean). Suppose every such boundary has a finite cover by coordinate slices that miss the original chart. None of the covering slices may be a divisor at infinity. Then there are finitely many simultaneous CM parameter tuples with invariant tuple in $A$. On a closed irreducible input of source defect at most one this gives [finiteness of all optima](../ZilberPink/BoundaryCMCriterion.lean).
* [Slices that meet the input](../ZilberPink/BoundaryCMConclusion.lean). Fix a countable set of finite invariant values. At each boundary point suppose at most two coordinates are infinite or have a value outside that set. [Inversion is undone](../ZilberPink/BoundaryCMNarrow.lean) before testing the finite values. Then optima are finite on every closed irreducible input of source defect at most one mapping into $A$. CM tuples on lower-rank slices need not be finite.

If the CM tuples are infinite, take a sequence with unbounded maximum discriminant index and choose [one simultaneous conjugation for each tuple](../ZilberPink/BoundaryCMSample.lean). It sends one coordinate of maximum index to the principal singular modulus. Along a subsequence a single chart bounds all the conjugated coordinates. Take the preceding polynomial identity on the **original algebraic sample**. The original complex input need not be invariant under conjugation. [Subpower bounds](../ZilberPink/BoundaryCMProductBound.lean) for inverse distances to the conjugated slice values contradict [the size of the principal modulus](../ZilberPink/BoundaryCMIdentity.lean).

For the second condition, infinitude forces [one boundary point](../ZilberPink/BoundaryCMPoint.lean) and one actual CM tuple to agree on all the finite coordinates of that point lying in a specified countable set in chart coordinates. [Baire's theorem and finitely many components](../ZilberPink/BoundaryCMFiniteSlices.lean) reduce the narrow boundary condition to a finite set of values. Outside the corresponding slices, CM tuples are finite. On the remaining closed subset the orbit dimension is at most two. The [small-support argument](../ZilberPink/RealCMSupport.lean) then applies.

See also [Fowler on multiplicative independence of modular functions](https://arxiv.org/abs/2005.13328). These results address the indicated inputs and make no claim of a new proof of general André–Oort.
