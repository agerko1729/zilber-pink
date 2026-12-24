# Modular Mordell–Lang and optimal subvarieties of Legendre powers

[André–Oort](ANDRE-OORT.md) · [Period graphs](PERIOD-GRAPHS.md) · [Compact counting](COMPACT-COUNTS.md) · [The remaining Zilber–Pink problem](../THEOREM.md)

Let $L=\mathbb C\setminus\{0,1\}$ be the Legendre parameter line. Fix a finite tuple $b$ of parameters in $L$, possibly transcendental. Let $\Gamma_b$ consist of all CM parameters and all parameters whose elliptic curve is isogenous to one of the curves at $b$. In Lean [PeriodMatch](../ZilberPink/CorrespondencePointGraph.lean) expresses isogeny by a rational fractional linear change of periods of positive determinant. For an irreducible Zariski closed $Y\subseteq L^k$, let $Y_{\rm mov}$ be the closure of its projection onto the coordinates nonconstant on $Y$.

**Modular Mordell–Lang.** $Y\cap\Gamma_b^k$ is Zariski dense in $Y$ if and only if $Y_{\rm mov}$ is special and every constant coordinate of $Y$ belongs to $\Gamma_b$.

The [main declarations](../ZilberPink/ModularOrbits/Theorem.lean) are in `ZilberPink.Legendre.HeckeExcess.Orbit`. The equivalence is `modular_mordell_lang`. Taking $b$ empty gives André–Oort. The [description by Hecke correspondences](../ZilberPink/AndreOort/Hecke.lean) applies to the special projection. We call $Y$ weakly special when this projection is special, allowing arbitrary constants.

More generally, take **any union $T$ of coordinatewise Hecke orbits** contained in $\Gamma_b^k$. One can prescribe different orbits in different coordinates and omit CM points. By `dense_iff_meets`, $Y\cap T$ is dense in $Y$ precisely when $Y$ is weakly special and meets $T$. For any Zariski closed $A\subseteq L^k$, the maximal weakly special members of $A$ meeting $T$ are exactly the irreducible components of $\overline{A\cap T}^{\,\rm Zar}$, hence finite. This is `maximal_meeting_eq_components`.

[Habegger–Pila, *Some unlikely intersections beyond André–Oort*, Theorem 3](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=4) allows an arbitrary complex input on a power of the $j$-line and requires the prescribed $j$-values to be algebraic. [Pila, *Special point problems with elliptic modular surfaces*, Theorem 6.6](https://people.maths.ox.ac.uk/pila/EMS.pdf#page=25) allows arbitrary complex sources in a broader setting. The result here concerns modular curves in Legendre coordinates. For related finiteness statements with relative optimality, see [Aslanyan, *Some remarks on atypical intersections*, Theorem 5.6](https://arxiv.org/pdf/1905.00827#page=11).

## Which optima are finite?

Write $a(W)$ for the generic number of distinct non-CM isogeny classes among the coordinates of $W$. The **source defect** is $e(W)=a(W)-\dim W$. A member $W\subseteq Y$ is optimal if every strictly larger irreducible member of $Y$ has strictly greater defect.

**If $e(Y_{\rm mov})\le1$, then $Y$ has only finitely many optimal subvarieties.** This is `finite_optima_moving_one`. For example, the moving projection may be a hypersurface, with arbitrarily many independent non-CM constants appended. For general $Y$, `finite_optimal_special` gives finiteness of the weakly special optima with all constants in $\Gamma_b$.

To see why deleting constants helps, let $C(W)$ be the set of non-CM isogeny classes of the constant coordinates of $W$, and $C_b$ the corresponding set for $b$. [Adjoining $b$](../ZilberPink/ModularOrbits/ConstantFactors.lean) changes the defect to

$$
e_b(W)=e(W_{\rm mov})+|C(W)\cup C_b|
      =e(W)+|C_b\setminus C(W)|.
$$

The added term cannot increase on restriction, so ordinary optimality implies optimality for $e_b$. The minimum possible value is $|C_b|$, attained exactly on the members characterized by modular Mordell–Lang. Choose $b$ to list the constants of $Y$. If $e(Y_{\rm mov})\le1$, every proper optimum must attain that minimum and be maximal among the members attaining it.

## Counting by cusp depth and arithmetic indices

[`RelationBox.index_bound`](../ZilberPink/ModularOrbits/Counting.lean) applies to complex optimal points of a fixed $Y$. For any integer $m\ge0$ there is $B=B(Y,m)$ such that for $H\ge B$ the number of distinct such points satisfying the following bounds is at most $BH^{E_k}$.

- Every coordinate satisfies $\log\max(1,|j(x_i)|)\le H$.
- Each CM coordinate has absolute primitive discriminant at most $H^m$.
- Each isogenous pair has minimum positive Hecke determinant at most $H^m$. Unmatched pairs have index zero.

The exponent is $E_k=32k^2+25k-8$ for $k>0$ and $E_0=0$, by the recurrence for [`Cuts.cost`](../ZilberPink/CompactCounts/Cuts.lean). In particular it is independent of $m$. A determinant correspondence allows imprimitive integral matrices.

For algebraic $j_i=j(x_i)$ put $D=[\mathbb Q(j_1,\ldots,j_k)\mathbin{:}\mathbb Q]$. For each fixed $C$, `finite_optimal_growth` gives finiteness of the optimal points satisfying

$$
h(j_i)\le C D^{1/(E_k+1)}\qquad\text{for every }i,
$$

where $h$ is absolute logarithmic Weil height. Applying `finite_optimal_of_growth_bound` with `RelationBox.growth_bound` allows the joint degree of the Legendre parameters in place of $D$. The indices grow at most polynomially in that degree under the height hypothesis. Averaging bounds the archimedean cutoff on a positive fraction of the conjugates. See [Binyamini, *Point counting for foliations over number fields*, Remark 41](https://arxiv.org/pdf/2009.00892#page=31) for the strategy of averaging heights and subdividing near the cusp.

## Why the count works for arbitrary complex sources

1. **Control period motion.** At an optimal point choose one representative period per non-CM class. The remaining periods satisfy fractional linear relations or CM quadratics. On the algebraic locus $W$ of a moving germ, [the monodromy orbit dimension](../ZilberPink/ModularOrbits/Classes.lean) is at least $a(W)-|C(W)|$. Each class meeting a constant slot also removes a free period from the algebraic dimension bound. Thus the loss of $|C(W)|$ cancels. By optimality and the period-graph inequality, an immersed incident germ with moving base has dimension strictly less than the dimension of the Zariski closure of the varying coefficient germ. See [`mixed_germ`](../ZilberPink/ModularOrbits/Periods.lean).
2. **Count near the cusp.** [Reduced periods and integral relations](../ZilberPink/ModularOrbits/Witnesses.lean) give $4k$ rational coefficients of size at most one with a common denominator bounded by a power of $H$. The [translated analytic equations](../ZilberPink/ModularOrbits/Incidence.lean) extend to limiting nome zero. Compact counting is uniform across translations, with the translation parameters fixed along each tested germ. Summing over $O(H^k)$ translation vectors gives the stated exponent.
3. **Keep enough conjugates.** Fix finitely many complex numbers preserving $Y$ and optimality, together with the transcendental sources. For a parameter matched to a transcendental source $s$, its minimum determinant $N$ is [at most its orbit size over $\mathbb Q(j(s))$](../ZilberPink/ModularOrbits/Indices.lean). [Fixing the extra constants](../ZilberPink/ModularOrbits/FieldOrbits.lean) costs a bounded factor. Among the distinct invariant values in the full determinant-$N$ correspondence over $j(s)$, at most $O_s(N\tau(N)/T)$ have $\log\max(1,|j|)\ge T>0$, where $\tau$ counts divisors. The [cusp estimate](../ZilberPink/ModularOrbits/Cusp.lean) counts short bottom rows and residues of the top row. Each invariant has at most six Legendre preimages. This gives a small exceptional fraction without assigning heights to transcendental values.
4. **Compare the bounds.** For CM and algebraic sources, [Weil heights give the exceptional fraction](../ZilberPink/ModularOrbits/Anchors.lean). Projection of a finite joint conjugacy orbit onto any coordinate orbit has equal-sized fibers. At least half the joint orbit of size $M$ therefore passes all cutoffs with $H=O(M^{1/(E_k+1)})$ and a fixed $m$. [The comparison](../ZilberPink/ModularOrbits/Conjugates.lean) bounds $M$. Only finitely many allowed parameters have bounded orbit size. This proves `finite_complex_orbits`. Induction on coordinate projections then gives the density theorem, using a [common proper closed subset](../ZilberPink/HeckeExcessUniform.lean) containing the relevant members when projection to their constant slots is dominant.

## Fibers and period images

[`finite_optimal_isolated_orbits`](../ZilberPink/ModularOrbits/Fibers.lean) allows a tuple of regular scalars with complex coefficients to supply the arithmetic control. Its values must be singular moduli or lie in Hecke orbits of finitely many **algebraic** invariants. The optimal point must be algebraic and a singleton component of its fiber. If $Y$ is defined over $\overline{\mathbb Q}$, its optimal points are automatically algebraic. On such a curve one nonconstant invariant suffices. For $Y$ defined over $\overline{\mathbb Q}$ in any dimension, `finite_optimal_residual_one` applies when the selected coordinates satisfy the same orbit restriction and account for all but at most one unit of the drop in orbit dimension from $Y$ to the point. Optimality then forces isolation in the fiber.

For a regular $f$ from a smooth irreducible complex model to $L^k$, the pullback **period defect** on $W$ equals $e(\overline{f(W)}^{\,\rm Zar})$. [`Orbit.period_optima_pullback`](../ZilberPink/ModularOrbits/Pullbacks.lean) gives finiteness of period optima in an irreducible input when the moving defect of its image closure is at most one, with arbitrary fiber dimensions. When the bound holds on the whole model, the maximal numerically atypical special members are finite in number. For `Orbit.bku_pullback` also assume a domain level containing monodromy, a proper period map, and period dimension zero on every component over the singular locus of the period image in that quotient. Finitely many singular values suffice. The atypical locus is then a proper finite union of special subvarieties.

The constants in the count are existential. For larger moving defect the argument leaves open optima of intermediate defect and gives no general height bound on optimal points.

See [the index criterion](MODULAR-INDICES.md) for the extension to complex inputs of the isolation and residual loss tests, and the arithmetic obstacle in larger defect.
