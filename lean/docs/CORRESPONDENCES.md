# Finiteness for correspondences of period curves

**Proved in Lean.** For an external direct sum of two polarizable integral variations of the same pure weight on **any two smooth complex curves**, only finitely many atypical subvarieties dominate both curves. This counts all such members, including those meeting only the singularity condition. On a product of any finite number of punctured affine lines the corresponding finiteness theorem covers **divisors** dominant over each line. [The general conjecture](../THEOREM.md) remains open in Lean.

## Two smooth curves

[`BKU.dominatingBoth_finite`](../ZilberPink/Correspondences/Curves.lean) applies at any admissible domain level containing monodromy with a proper period map. It counts all members, including those whose entire period image lies in the singular locus of the image of the base. The analytic version uses reduced image closures without properness. Neither the monodromy ideals nor the fields of definition are restricted.

On each curve, take a dense open with a finite covering onto a punctured affine line. Push forward both systems. Pulling them back gives a local Hodge quotient onto the original pair. Any correspondence dominant over both factors meets the product of the opens, and an orbit loss of at least two persists on its projected closure. The punctured-line result below gives finitely many such closures. Above each, there are only finitely many divisorial components. Singularities contribute at most finitely many more divisors at the supplied level. There is also a bound on the number of points in each fiber of the resulting finite family, uniform in the parameter. See the [application to fixed parts](TERNARY.md#which-atypical-members-descend).

This leaves isolated points and members contained in coordinate fibers untreated. The more specific criteria below are for punctured lines.

## Hypotheses and the two outstanding point problems

Take two polarizable integral pure variations $V,W$ of the same weight on $X=\mathbb A^1_{\mathbb C}\setminus P$ and $Y=\mathbb A^1_{\mathbb C}\setminus Q$, with $P,Q$ arbitrary finite sets. Let $S=X\times Y$ and $U$ be the sum of their separate pullbacks. Use $a(Z)$ for the dimension of the generic Hodge orbit on $Z$, $p(Z)$ for its period dimension, and $\delta(Z)=a(Z)-p(Z)$. Dominance means that the projection has Zariski dense image. Neither projection is required to be a finite morphism.

| Statement | Scope |
|---|---|
| [`Variation.coupled_polynomial`, `coupled_finite`](../ZilberPink/BKUCoupledFinite.lean) | One nonzero polynomial in the two complex coordinates vanishes on every irreducible closed $Z$ dominant over both lines with $a(S)-a(Z)\ge2$. There are finitely many such $Z$. |
| [`BKU.finite_bothDominant`](../ZilberPink/BKUBranchLocus.lean) | Finiteness in the actual atypical family at a domain level with proper period map. The analytic version uses the period closure and needs no properness. |
| [`BKU.mixed_product_divisors`](../ZilberPink/BKUBranchProducts.lean) | At a domain level with proper period map, finitely many atypical divisors retain every coordinate image. The result includes locally represented systems. `BKU.retaining_divisors_analytic` treats the period closure without properness. |
| [`BKU.product_iff_points`](../ZilberPink/BKUBranchCriterion.lean) | For the given two-line product and proper level, finiteness of **all maximal** atypical members is equivalent to the two requirements below. |

1. There are a vertical and a horizontal slice with generic orbit dimension $a(S)$ on each, such that each contains only finitely many points of orbit loss at least two. Use the restriction of **the joint variation** to each slice, including the summand that becomes constant.
2. There is a bound on the [intrinsic Hodge height](HEIGHT.md) of the special singleton members of the atypical family lying on no atypical curve. This includes singletons qualifying by singularity alone. No isolation in the classical topology is required.

The first requirement is [equivalent to finiteness of all atypical curves](../ZilberPink/BKUBranchCriterion.lean). The second is [equivalent to finiteness of the remaining maximal members](../ZilberPink/BKUBranchSurface.lean). Neither requirement is proved in general.

On every irreducible curve $Z$ in $S$, [Lean proves](../ZilberPink/BKUBranchPeriod.lean)

$$
\delta(Z)<\delta(S)\quad\Longleftrightarrow\quad a(S)-a(Z)\ge2.
$$

Any strict orbit drop on a curve makes it special, since its only strict irreducible enlargement is the surface. With both projections dominant, a strict orbit drop forces $p(S)=2$ and $p(Z)=1$. For the other atypicality clause, the inverse image of the singular locus of the period closure is proper Zariski closed. It contains [only finitely many divisors](../ZilberPink/BKUBranchDivisors.lean).

To understand why the slice test is necessary, choose marks avoiding all special singletons and all special coordinate fibers parallel to the chosen slice. There are only countably many coordinate values to exclude. On [suitable slices](../ZilberPink/BKUFiberBranchGeneric.lean), a point losing at least two dimensions is on a curve with that loss, by enlargement at unchanged orbit dimension. [Its two possible sources](../ZilberPink/BKUFiberBranchExact.lean) are perpendicular fibers and intersections with the dominant curves above. The latter intersections are finite. Conversely, every such perpendicular fiber contributes a point on every parallel slice of full orbit dimension. See the [slice equivalences](../ZilberPink/BKUFiberBranchFinite.lean).

Finiteness of all atypical curves [requires finiteness of the exceptional points on both original lines](../ZilberPink/BKUFiberBranchNecessary.lean). If in both systems [algebraic monodromy accounts for the entire generic orbit dimension](../ZilberPink/BKUFiberBranchMoving.lean), the first requirement is equivalent to finiteness of the points losing at least two orbit dimensions on each **original** line. [The proof](../ZilberPink/BKUFiberBranchFactors.lean) shows additivity of the orbit dimension on the relevant coordinate fibers. No such additivity of point ranks throughout the surface is used.

## How one polynomial controls all the dominant curves

The proof uses no estimate for algebraic point heights and makes no claim about the degree or field of definition of its polynomial. The essential input is a filtration identity **on a germ**.

1. On a smooth dense piece of $Z$, the [joint monodromy Lie algebra](../ZilberPink/BKUDualGraph.lean) maps onto both individual algebras. A strict orbit loss makes it a proper subalgebra of their sum. Pass to the moving adjoints, which have full infinitesimal monodromy. Project away the separate kernels of the relation. The remaining common part gives flat complex linear maps $L,R$ in opposite directions preserving the two filtrations along an analytic graph. Their composite $E=LR$ on the second space is a rational idempotent commuting with its generic group. [The orbit loss](../ZilberPink/BKUCoupledLoss.lean) is bounded by the [filtered rank on this part](../ZilberPink/BKUCoupledProjected.lean). Fullness and simplicity of the original systems are unnecessary.
2. [Choose a mark](../ZilberPink/BKUCoupledBranch.lean) off any prescribed polynomial zero set that fails to contain $Z$. The projected velocity can be required to move the flag at the mark. There are only countably many rational projections to consider in a fixed marking, and for each eligible projection the stationary set is locally discrete.
3. Let $D(x),C(y)$ be fundamental matrices in adapted frames with rational connection matrices $A(x),B(y)$ over $\mathbb C$. Along $x=g(y)$, set $T=C L D^{-1}$. Then $T'=BT-g'TA$. Preservation of the filtrations says that specified entries of $T$ vanish. [One such entry](../ZilberPink/BKUTransferInitial.lean) has $(BT)_{ij}\ne0$ at the mark. Hence $(TA)_{ij}\ne0$ there and $g'=(BT)_{ij}/(TA)_{ij}$ near the mark. The [rational differential expressions](../ZilberPink/BKUMatchJet.lean) make the vanishing of every Taylor coefficient a polynomial test on the initial state $(x,y,T)$. This step extends the library’s [Legendre jet argument](../ZilberPink/HeckeExcessJets.lean).
4. Suppose the marks for this entry were Zariski dense in the plane. An [analytic arc](../ZilberPink/BKUMatchDense.lean) in the Zariski closure of the initial states projects to $(x+s,y)$ and starts at an actual match. [Implicit solution](../ZilberPink/BKUMatchImplicit.lean) keeps the chosen entry zero. The jet tests and analytic continuation give [all the forward filtration equations](../ZilberPink/BKUMatchDeform.lean) on a common neighborhood. [Uniqueness](../ZilberPink/BKUTransferObstruction.lean) recovers the original graph at $s=0$, so the original reverse map is available along this whole central germ. No reverse map is assumed on the other slices.
5. Differentiate in both directions and [eliminate the first velocity](../ZilberPink/BKUTransferTangent.lean). With $L_s$ the varying flat matrix, the action of $E(\partial_sL_s|_0)RE$ is tangent to the projected period curve and moves its central flag. [Projected rigidity](../ZilberPink/BKUSupportRigid.lean) then forces the filtered rank to be at most one, contradicting the orbit loss of at least two.
6. Multiply the nonzero equations for the finitely many choices of entry. [The resulting polynomial](../ZilberPink/BKUTransferPolynomial.lean) must vanish on each entire dominant curve by the freedom of the mark in step 2. Each curve is a component of this proper closed subset of the surface.

For a [match of entire flags](../ZilberPink/BKUMatchPolynomial.lean), take $R=L^{-1}$. Full infinitesimal monodromy and orbit dimension at least two on the second line suffice. If neither original monodromy Lie algebra has a nonzero proper rational ideal, a strict joint loss already gives such a match on the moving adjoints. [`Variation.dual_finite`](../ZilberPink/BKUDualFinite.lean) then counts all dominant curves of **any** strict loss, provided the second moving adjoint has orbit dimension at least two.

### Infinitesimal symmetries on a punctured line

Let $V$ be a polarized integral variation on a finitely punctured complex plane. In a realization $R$, write $C(t)$ for the local frame at a chosen mark $x$ and $C'=AC$. Assume the filtration in this frame is the fixed coordinate filtration, with stabilizer Lie algebra $F$, and the algebraic monodromy Lie algebra is the generic group Lie algebra at one mark. No simplicity or irreducibility of the representation is required.

[*symmetry_parabolic_of_full*](../ZilberPink/BKUSymmetryRigid.lean) assumes generic orbit dimension at least two. If a constant complex matrix $S$ satisfies $C(t)SC(t)^{-1}\in F+\mathbb C A(t)$ throughout the germ, then $C(x)SC(x)^{-1}\in F$. This forbids a tangent action with nonzero image at the center. It allows matrices preserving the flag. [*finite_parabolic_of_pos*](../ZilberPink/BKUSymmetryStationary.lean) needs only positive generic orbit dimension. It uses rational functions of the plane coordinate for the entries of $A$, with complex coefficients and poles only at the punctures and infinity, to prove that the set of unpunctured $t$ with $A(t)\in F$ is finite. The first theorem does not require this rationality.

The [linear minors](../ZilberPink/BKUSymmetrySpace.lean) detect proportionality modulo $F$ at nonstationary points and [continue around loops](../ZilberPink/BKUSymmetryReturn.lean) through stationary points. Their common germ kernel is preserved under conjugation by algebraic monodromy, [even for a complex subspace](../ZilberPink/BKUSymmetryNormalizer.lean). If $S$ moves the flag, put $Y=CSC^{-1}$ and let $X$ be the conjugate by $C$ of the Hodge grading at the center. The grading belongs to the monodromy Lie algebra, so the bracket of that grading with $S$ is again in the kernel. [Ratios of entries](../ZilberPink/BKUSymmetryPivot.lean) give holomorphic $u,v$ with $A-uY\in F$ and $[Y,X]-vY\in F$. For $g'=uv,\ g(x)=0$, the difference $X-gY$ [solves a commutator equation](../ZilberPink/BKUSymmetryLine.lean) with coefficient $A-uY$ and forcing term $u([Y,X]-vY)$. Its initial value belongs to $F$, so [all its Taylor derivatives lie in $F$](../ZilberPink/BKUSymmetryEquation.lean). Thus [the grading itself acts tangentially](../ZilberPink/BKUSymmetryPropagation.lean). Commuting with the grading then [recovers every generic Lie direction modulo the parabolic](../ZilberPink/BKUSymmetryGrading.lean), contradicting the tangent-line bound. This concerns the symmetries of an individual period germ. By itself it does not prove finiteness of correspondences or of isolated special points.

### Invariant summands and permutation by monodromy

The [projected calculation](../ZilberPink/BKUSupportRigid.lean) keeps the same assumptions on the frame and the monodromy Lie algebra. Let $E^2=E$ be any complex matrix commuting with the generic group at the mark, and let $p(t)=C(t)E C(t)^{-1}$. The [rank on this summand](../ZilberPink/BKUSupportRank.lean) is the complex dimension, modulo the central filtration stabilizer, of the image of the generic Lie algebra by $X\mapsto EXE$. If throughout the germ $p(t)(C(t)SC(t)^{-1}-c_tA(t))p(t)$ lies in $F$ for some scalar $c_t$, and $ESE$ moves the central flag, then this rank is at most one. Positive rank already implies [nonstationarity](../ZilberPink/BKUSupportStationary.lean) of $pAp$ modulo $F$ on a sufficiently small punctured neighborhood. No global finite bound for stationary points of the projected motion is asserted here.

The [adjusted coefficient](../ZilberPink/BKUSupportProject.lean) is $A-(1-p)A(1-p)$. It agrees with $pAp$ modulo $F$ because $p$ and $p'=[A,p]$ preserve the coordinate filtration. It gives the [exact derivative](../ZilberPink/BKUSupportFrame.lean) by commutator on each $C E S E C^{-1}$. Only [loops in the generic group](../ZilberPink/BKUSupportReturn.lean) are needed to carry the projected minors back to the same projector. They are Zariski dense there by full infinitesimal monodromy. Thus the argument allows permutation of the summands by other loops. The [propagation step](../ZilberPink/BKUSupportPropagation.lean) uses $E\,\mathrm{grade}\,E$ in place of the grading. Its bracket with $ESE$ equals the bracket of the original grading with $ESE$.

[Transport along any path](../ZilberPink/BKUSupportTransport.lean) preserves the rank when the projector is transported too. The [local result with a moving center](../ZilberPink/BKUSupportRecenter.lean) uses actual short paths to compare frames throughout each germ. The rank bound therefore still applies in the original marking to any sufficiently nearby center and any constant matrix acting tangentially on that germ with nonzero value there.

## Retaining individual images on products

Consider a list of same-weight systems on punctured affine lines, pulled
back by regular maps on a smooth irreducible model. The punctures, maps,
ranks, and systems can vary from slot to slot. Fix any irreducible input
`Y`. By [`retains_iff`](../ZilberPink/BKUCrossLine.lean), an irreducible
`Z ≤ Y` **retains** the individual projected images exactly when each
coordinate nonconstant on `Y` remains nonconstant on `Z`. In particular,
the results below do not control singleton drops when some coordinate
varies on `Y`.

* [`mixed_divisors_finite` and `power_divisors_finite`](../ZilberPink/BKUCrossConclusion.lean)
  give finitely many retaining divisors of strictly smaller source defect
  in the whole product. This holds for arbitrary complex punctures and
  systems, with no restriction on the monodromy ideals or orbit
  dimensions. It includes ordered powers with an extra parameter on which
  the systems do not depend. `represented_period_divisors` includes strict
  period-defect drops of any locally represented system. For a general
  input the sufficient dimension condition is that the dimension of
  every joint fiber is at most `k`, and `k` plus the number of distinct
  axes is at most the dimension of the input.
* [`doubleDrops_finite`](../ZilberPink/BKUCrossConclusion.lean) applies in any
  codimension on any input when the loss on **one pair** is at least
  two and both detecting images are retained. The maximal members are
  finite. Their union has a uniform bound on the denominator of a pair
  projector witnessing a strict drop at each point. This does not
  bound every projector associated to a point. `retained_optima_of_two`
  gives finiteness for all retaining relative source optima when at most
  two coordinates vary. More generally, `ExceptPair.retained_optima` and
  `ExceptPair.retained_defects` allow one unordered jointly dominant
  pair with no finiteness hypothesis on its losses of one.
* If every system has monodromy Lie algebra with no nonzero proper
  rational ideal and its moving part has orbit dimension at least two,
  [`retained_finite_of_large`](../ZilberPink/BKUCrossProducts.lean) applies to
  every input in every codimension. It gives finite retaining optima
  and a uniform pair-projector bound throughout the union of retaining
  strict orbit drops. Only finitely many drops are maximal. [`FinitePairs.special_finite`](../ZilberPink/BKUCrossGrowth.lean)
  also gives finitely many retaining path-special subvarieties inside
  the input. In `finitePairs_of_dominant`, the moving dimension need
  be at least two on only one end of each jointly dominant pair.

The proof uses the [pair loss test](../ZilberPink/PairDropList.lean),
[the two-line estimate](../ZilberPink/BKUCoupledFinite.lean), and, in the
last case, [the bound with rational ideal hypotheses](../ZilberPink/BKUDualFinite.lean).
A strict loss on two retained coordinates forces the original pair
image to be the whole surface and the smaller image to be a curve
dominant over both lines. [Deleting either coordinate](../ZilberPink/BKUCrossDimension.lean)
preserves the fiber bound on the smaller input. On a divisor of a
full product a second deletion would contradict the dimension bound.
[Subadditivity](../ZilberPink/BKUCrossLoss.lean) then gives equality
of the full orbit loss and the loss of the detecting pair. A strict
source-defect drop costs at least two in orbit dimension. In higher
codimension several pairs can contribute, so the divisor argument
alone gives no finiteness assertion there.

## Arithmetic descent with unchanged projections

The [descent proof](../ZilberPink/BKUCrossRetained.lean) works for arbitrary
smooth irreducible targets in place of the lines. On a stable source
model, if taking the arithmetic envelope preserves all individual
image closures of a subvariety, it preserves the joint orbit rank.
Consequently, on an input defined over the algebraic numbers, every
retaining relative optimum is defined over the algebraic numbers.
Neither the maps nor the targets have to be defined over the algebraic
numbers. The statement allows a locally represented system in place
of the joint one. For example, in a stable product of two smooth
models [`product_special_defined`](../ZilberPink/BKUCrossArithmetic.lean)
applies to all path-special subvarieties dominant over both factors.
On a stable product of punctured lines [`dual_defined`](../ZilberPink/BKUCrossDescent.lean)
applies to every such dominant correspondence with any strict orbit
loss, including a loss of one. Descent by itself gives no finite count.

A rank gain on the envelope would force a
[proper monodromy ideal](../ZilberPink/BKUAnchorSimpleNormal.lean) on
nested smooth pieces. Equal projected images give
[unchanged projected monodromy Lie algebras](../ZilberPink/BKUCrossMonodromy.lean)
via dominant lifts in both directions over a smooth piece of the image.
For two factors, modulo that ideal every matrix has representatives
supported on either block. Opposite blocks commute, so
[perfectness forces the ideal to be the whole algebra](../ZilberPink/BKUCrossIdeal.lean).
Pair detection gives the assertion for finite lists.

## Relation to earlier work

These are direct formal proofs in a special setting of geometric Zilber–Pink. [Baldi, Klingler and Ullmo, Theorem 3.1 and Remark 3.2](https://arxiv.org/pdf/2107.08838#page=6) give an alternative for components of the closure of the positive-period atypical locus. Their [Definition 3.24 and Corollary 3.25](https://arxiv.org/pdf/2107.08838#page=10) concern finite surjective self-correspondences. [Baldi and Urbanik, Theorem 7.1 and Lemma 7.5](https://arxiv.org/pdf/2406.16628#page=38) give a general description by finitely many families for monodromically atypical weakly special subvarieties. This library counts individual dominant curves for an external direct sum on two punctured lines by a differential argument and transfers the result to two smooth curves. It does not formalize those general geometric theorems or assume them as axioms. For the descent results see also the [comparison with Saito–Schnell and Klingler–Otwinowska–Urbanik](ENVELOPES.md#relation-to-earlier-work).

[Inspect the types and logical axioms](../THEOREM.md#inspect-the-actual-types).

## Orbit drops on subvarieties dominant over punctured lines

[Projected](../ZilberPink/BKUProjected.lean) treats regular pullbacks of
same-weight variations from punctured complex lines to any smooth
irreducible model. A qualifying subvariety must have dense image on
each individual line. The maps need not be jointly dominant and
there is no arithmeticity hypothesis.

For two terms, `Term.pair_cuts_one` detects any loss of at least two
orbit dimensions between nested subvarieties with qualifying lower
member. For longer lists assume each monodromy Lie algebra has no
nonzero proper rational ideal. If at most two distinct terms have
moving adjoint orbit dimension below two, `cuts_one` gives the
same result. With at most one, `cuts_zero` detects every strict
loss. The proof takes inverse images of the finitely many
[dominant correspondences](../ZilberPink/BKUCoupledFinite.lean)
or their [correspondences for a loss of one](../ZilberPink/BKUDualFinite.lean).
The [estimate for losses relative to a sublist](../ZilberPink/BKUResidualSmallPairs.lean)
retains the threshold from the smaller terms. Adjoining an arbitrary
period-zero summand or passing to a local Hodge representation
preserves the threshold.

Fix any complex closed input. Intersect it with all subsets of
the finite list of closed sets and take irreducible components.
Each qualifying subvariety is contained in one of these components
with orbit rank increasing by at most the threshold $c$. For
$c\leq1$ this proves finiteness of qualifying relative optima and,
at a domain level with proper period map, qualifying maximal
members of the BKU atypical family. Both atypicality clauses
are included. For $c=0$ all qualifying special members are finite.

`Cuts.uniform_cert` gives a uniform denominator bound $N$ for
projectors onto Lie spaces of filtered rank at most $a_V(Z)+c$ at every point of every
qualifying $Z$. Given a regular map $f$ from another smooth model,
a list $K$ whose joint system is locally represented by the
pullback of $V$, and an irreducible input $Y$ there,
`Cuts.pair_bound` gives a uniform bound on pair projector denominators for all
$x\in Y$ lying over qualifying $Z$ with
$a_V(Z)+c<a_K(Y)$. The pair may depend on $x$. This applies even to
isolated intersections. The bound is existential. Points with no
such stratum through their image remain outside the estimate.
