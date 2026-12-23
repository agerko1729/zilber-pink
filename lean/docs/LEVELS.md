# Separating Zilber–Pink by adjoint Hodge level

The [isolated point criterion](ISOLATION.md) further restricts the lists and the points that need to be tested.

[`BKU.conjecture_iff_levels`](../ZilberPink/OrbitLoss/Conjecture.lean) proves that the [proper-map conjecture](../ZilberPink/BKUStatement.lean) is equivalent to the conjunction of two universal assertions. **Both remain open in Lean.**

- `BKU.LowConjecture` asks for finiteness of the maximal atypical special subvarieties when every Hodge type $(j,-j)$ of the generic Mumford–Tate Lie algebra has $|j|\le 2$. It retains the proper map, finite-index neat integral level inside the real identity component and singular-image clause of the original conjecture.
- `BKU.HighAlgebraicity` asks for Zariski closedness of the union of **all** proper special subvarieties when **each** nonzero rationally simple ideal of the connected monodromy Lie algebra has a degree $j< -2$. The matrix test is noncontainment in $F^{-2}$. This test imposes no properness, neatness or restriction on the fixed part.

The [upper bound](../ZilberPink/OrbitLoss/Filtration.lean) and the [ideal test](../ZilberPink/OrbitLoss/Level.lean) can each be checked at one point. A variation with factors of different levels can satisfy neither hypothesis. The equivalence covers these variations too.

## Equivalent point tests

Write $a(Z)$ for the generic flag orbit dimension along $Z$ and $p(Z)$ for its period dimension. The source and period defects are $a(Z)-\dim Z$ and $a(Z)-p(Z)$ respectively. Loss at $x$ means $a(S)-a(\{x\})$ on the base $S$.

[`OrbitLoss.conjecture_iff_nondensity`](../ZilberPink/OrbitLoss/Estimates.lean) asks for Zariski non-density of each of the following sets. Test all smooth bases of dimension $d>0$ and finite sets of [neat weight-zero moving factors](../ZilberPink/OrbitLoss/Factors.lean) with rationally irreducible monodromy. Each monodromy Lie algebra is rationally simple and equals the corresponding generic Lie algebra. The [factor conditions](../ZilberPink/IrredFactorsList.lean) include equality of the lattice rank and the dimension of the monodromy Lie algebra. Generic orbit dimensions must add on every subset.

1. Above level two, take one factor or two with the same orbit dimension and maximum absolute adjoint index. Test points with positive joint loss and zero loss on every proper subset.
2. At level at most two, test joint loss greater than $d$ with loss at most $d$ on every proper subset. The generic orbit dimension exceeds $d$. The [size and matching conditions](../ZilberPink/PointBounds/Pairs.lean) require $n\le 2\lfloor(d+2)/2\rfloor$ or $n+b\le 2(d+1)$, where $n$ counts factors and $b$ counts those of orbit dimension at least two. At $n=2(d+1)$ the loss on each subset counts the intact pairs of one perfect matching.

[`OrbitLoss.conjecture_iff_estimate`](../ZilberPink/OrbitLoss/Estimates.lean) replaces non-density by one [projector denominator bound](../ZilberPink/PairProjectorBound.lean) per base and list. At each tested point some pair must certify a strict drop. Repetitions within the pair are allowed. The pair and certificate may vary. No effective bound is given.

## How the reduction works

The [earlier point reduction](../ZilberPink/OrbitLoss/Estimates.lean) allows the universal test to start with a variation whose generic Lie algebra equals that of monodromy. Pass to a cover of a dense open and decompose at a neat level. This step does not justify throwing away the fixed part of an individual variation. [Separation](../ZilberPink/OrbitLoss/Separation.lean) preserves the exact joint loss upon deleting higher-level factors wherever they lose nothing together with the retained fixed part. [Minimal witnesses](../ZilberPink/OrbitLoss/Selection.lean) have additive generic orbit dimensions. The [product lemmas](../ZilberPink/OrbitLoss/Products.lean) preserve the respective level tests. For the low-level test, a weight-one lift and auxiliary Legendre parameters produce a proper period embedding without exceeding level two. In the other direction the general conjecture gives finite sets of source optima. The strict inequality below then gives a finite cover of the higher-level locus by proper specials.

## Consequences for a fixed variation

At a point attaining the ranks of a special $Z$, [horizontal rank loss bounds its source codimension](../ZilberPink/OrbitLoss/Codimension.lean). If each nonzero rationally simple monodromy ideal has level at least three, Lean proves

$$a(S)-a(Z)>\dim S-\dim Z$$

for every proper special. Otherwise the horizontal constraint would yield a nonzero monodromy ideal of level at most two. If each nonzero rationally simple ideal has level at least two, no irreducible closed $Z$ loses exactly one orbit dimension. [Specials failing the displayed inequality](../ZilberPink/OrbitLoss/High.lean) in a neat system remain special with unchanged orbit codimension after removing moving factors above level two.

Numerical atypicality replaces the right side by $p(S)-p(Z)$. At a proper domain level, if the displayed inequality holds for every proper special and no algebraic subvariety in a [period fiber](../ZilberPink/OrbitLoss/Fibers.lean) has dimension greater than $\dim S-p(S)$, the atypical family equals all proper specials. Finite fibers give $p(Z)=\dim Z$ even without properness. For $p(S)\le2$ the only possible exceptions to numerical atypicality under the strict source inequality are finitely many contracted divisors. When $p(S)\le2$ and the source inequality holds on all maximal proper specials, closedness of the full strict locus is still equivalent to finiteness of the maximal atypical subvarieties at a proper domain level.

On a [smooth curve](../ZilberPink/OrbitLoss/Curves.lean) under the properness and group hypotheses of the conjecture, the split occurs at **one**. Keep the stationary summand on both sides. Finiteness is equivalent to finitely many strict drops above level one and finitely many losses of at least two in the remaining system. When every nonzero rationally simple monodromy ideal has level at least two, `count_strict` gives the [subpower count](COUNTING.md) by intrinsic height for all strict drops, without the properness or group hypotheses.

If $p_V(S)=2$, [the surface criterion](../ZilberPink/OrbitLoss/Surfaces.lean) applies when $V$ locally represents $U$ of period dimension one, $a_V(S)\le a_U(S)+1$ and $U$ has finitely many [period-defect optima](../ZilberPink/OrbitLoss/Defect.lean) on $S$. At a proper domain level, consider each component $T$ of the inverse image of the singular locus of the period image. Finiteness follows if $p_U(T)=0$ whenever $a_V(T)=a_V(S)$. On a unirational base, the optima hypothesis is discharged for a selected sublist whose moving members have rank at most two.

## Related results

Baldi, Klingler and Ullmo take the minimum over rationally simple monodromy factors in [Definitions 4.13 and 4.15](https://arxiv.org/pdf/2107.08838#page=16). Their [Theorem 3.3](https://arxiv.org/pdf/2107.08838#page=6) excludes proper typical special subvarieties at level at least three. They identify the implication from Conjecture 2.5 to [Conjecture 3.5](https://arxiv.org/pdf/2107.08838#page=7), the higher-level algebraicity assertion. Their [§7.1](https://arxiv.org/pdf/2107.08838#page=28) uses period-image dimensions. Goel gives the horizontal source bound and strict source inequality in [Lemma 4.5 and Corollary 4.6](https://hexagonmath.org/pdf/2612.05291v1#page=11), using finiteness of optima for geometric variations to conclude algebraicity. Goel [lists the hypotheses of his Lean verification](https://hexagonmath.org/pdf/2612.05291v1#page=1). Here the source inequalities are proved for the stated integral variations. Universal algebraicity remains a separate obligation.
