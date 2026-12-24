# André–Oort for powers of the Legendre parameter line

[Zilber–Pink and the open estimate](../THEOREM.md) · [Compact counting](COMPACT-COUNTS.md) · [CM on the Legendre line](CM.md) · [Check the statements and axioms](../CheckBKU.lean)

There is also a [generalization to prescribed Hecke orbits](MODULAR-ORBITS.md). It allows arbitrary complex constants and imposes the pullback defect bound only on the moving coordinates.

## What Lean proves

Let $S=(\mathbb C\setminus\{0,1\})^k$ with the sum of the $k$ coordinate Legendre variations. A parameter $x_i$ is **CM** if its elliptic period belongs to an imaginary quadratic field. Equivalently, $j(x_i)$ is a singular modulus. For every irreducible Zariski closed $Y\subseteq S$,

$$
\overline{\{x\in Y: x_i\text{ is CM for every }i\}}^{\,\mathrm{Zar}}=Y
\quad\Longleftrightarrow\quad Y\text{ is Hodge special}.
$$

This is [Pila's André–Oort theorem for products of modular curves, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v173-n3-p11-p.pdf#page=2), specialized to the Legendre parameter lines. Lean proves it without assuming André–Oort, a counting theorem or a Galois estimate. There is no dimension, field, height or compactness restriction on $Y$.

The [main declarations](../ZilberPink/AndreOort/Theorem.lean) are in `ZilberPink.Legendre.HeckeExcess`.

| Declaration | Conclusion |
| --- | --- |
| `andre_oort` | The displayed equivalence |
| `finite_maximal_special` | A Zariski closed input, possibly reducible, contains only finitely many maximal special subvarieties |
| `finite_optimal_cm` | Only finitely many simultaneous CM points of $Y$ are optimal for the source defect $e(W)=a(W)-\dim W$ |
| `finite_optima_defect_one` | If $e(Y)\le1$, all optimal subvarieties of $Y$ form a finite set |

Here $a(W)$ is the generic orbit dimension. On the Legendre power it counts the generic non-CM isogeny classes among the coordinates. Source defect is nonnegative, and special members are precisely those of defect zero. If $e(Y)\le1$, each optimum other than $Y$ must therefore be a maximal special member. For larger defect, André–Oort alone leaves room for proper optima of positive defect.

The [Hecke characterization](../ZilberPink/AndreOort/Hecke.lean), `special_iff_hecke_component`, describes the special subvarieties as irreducible components of explicit loci. Choose a set of free coordinates. Each other coordinate is fixed at a CM parameter or related to a designated free coordinate by a correspondence of fixed positive determinant. Every component has dimension equal to the number of free coordinates. The correspondence allows **all integral matrices of that determinant**, including imprimitive ones. No identification with a single cyclic modular polynomial is used.

On the affine $j$-line power $\mathbb C^k$, `andre_oort_invariants` proves the corresponding statement for singular moduli. Their tuples are dense in a closed irreducible $C$ precisely when $C$ is the Zariski closure of the coordinatewise $j$-image of a special Legendre subvariety.

## What this gives for Zilber–Pink

Take a regular map from any smooth irreducible complex quasi-projective $B$ to $S$ and the pullback variation $V$. For a closed irreducible $Y\subseteq B$ write $\delta(Y)=a(Y)-p(Y)$, where $p(Y)$ is period dimension. This is the source defect of the closure of its image in $S$. If $\delta(Y)\le1$, the optima inside $Y$ for **period defect** are finite. No restriction on the fibers of the regular map is needed.

Suppose $\delta(B)\le1$. For instance, the image closure in $S$ can be a hypersurface. [`numerical_pullback`](../ZilberPink/AndreOort/Pullbacks.lean) proves finiteness of the maximal numerically atypical special members. For the **full BKU conclusion**, assume a domain level containing monodromy, a proper period map and period dimension zero on each component of the preimage of the singular locus of the period image at that level. Then `bku_pullback` gives a proper, finite union of atypical special subvarieties. Finitely many singular values suffice by `bku_finite_singular`. Smoothness before passage to the quotient need not control singularities in it.

[`finite_optima_zero`](../ZilberPink/AndreOort/Applications.lean) applies on an arbitrary complex model when elliptic charts compute pointwise orbit ranks by counting the non-CM isogeny classes. All optima of generic Hodge orbit dimension zero in any fixed closed input form a finite set. For a specified monodromy split, it suffices to have the rank presentation for the **moving part** and to test whether that part has generic orbit dimension zero. The stationary part can have arbitrary rank. This follows from subadditivity for the sum and the lower bound furnished by its stationary quotient. At a domain level containing monodromy with proper period map there are only finitely many maximal atypical members passing the same test.

An orbit of dimension zero has period dimension zero. A constant non-CM period can have a positive-dimensional Hodge orbit. These results do not dispose of all period-zero members. The [isolated point estimate](ISOLATION.md) for general integral variations remains open in Lean.

## The proof

Write $D$ for the degree over $\mathbb Q$ of the tuple of Legendre parameters. The proof compares a lower bound linear in $D$ with an upper bound growing strictly more slowly than $D$.

1. **Recover the flag.** If a plot of period variables in the upper half-plane gives the right modular invariant in each slot, one modular transformation per slot identifies their flags with those of the variation throughout the germ. The [proof](../ZilberPink/AndreOort/PeriodCoordinates.lean) uses countable analytic alternatives. It does not require an unramified local inverse of $j$.
2. **Exclude excess dimension.** Pair each period with an independent complex variable, initially its conjugate. If the sums and products of the pairs have algebraic dimension at most $q$, adjoining the ordered roots costs at most $q$ dimensions over the base locus, by Vieta's equations. At an optimal point, a moving base germ forces the monodromy orbit dimension on its algebraic locus to exceed the dimension of that locus. The [period-graph inequality](PERIOD-GRAPHS.md) then requires the dimension of any immersed incident germ with moving base to be strictly less than $q$.
3. **Work near the cusp.** Choose reduced periods $z_i$ and imaginary translations $\mathrm{i}n_i$, with $n_i$ nonnegative integers. In each bounded [translated chart](../ZilberPink/AndreOort/Translations.lean) record the two parameters $1/(n_i+1)$ and $\exp(-\pi n_i)$. The normalized quadratic data are
   $$
   z_i+\bar z_i,\qquad z_i\bar z_i/(n_i+1)^2.
   $$
   These are rational at a CM point. Allow the two roots to vary holomorphically in the incidence argument. Cross-multiplying the holomorphic numerator and denominator of $j$ in the nome gives equations even at limiting nome zero. The [lift back to the base](../ZilberPink/AndreOort/Incidence.lean) uses nonvanishing only at actual samples. The two translation parameters are fixed along each germ tested by the [analytic counting theorem](COMPACT-COUNTS.md#why-dimension-gives-a-count).
4. **Count uniformly.** Suppose every $\log\max(1,|j(x_i)|)\le H$ and every CM discriminant has absolute value at most $H^m$. The [quadratic estimates](../ZilberPink/AndreOort/Conjugates.lean) bound a common denominator and all numerators of the normalized data by a power of $H$. The number of translation vectors is at most $H^{2k}$ for large $H$. The [total count](../ZilberPink/AndreOort/Counting.lean) of distinct optimal CM points is at most $B H^e$. Crucially, $e$ is independent of $m$, though $B$ and the threshold may depend on it.
5. **Bound the degree.** Fix finitely many complex coefficients so that conjugation preserves the input and optimality. The [height estimate for singular moduli](../ZilberPink/QuadraticSum/Height.lean) and averaging give at least $\delta D$ distinct conjugates with all logarithms of step 4 at most $C D^{1/(e+1)}$ and discriminants at most $C D^4$. Choose $m=4(e+1)$ and $H=A D^{1/(e+1)}$ with $A$ sufficiently large. Then $\delta D\le B A^e D^{e/(e+1)}$, so $D$ is bounded. Finiteness of CM tuples of bounded degree gives `finite_optimal_cm`.
6. **Handle positive dimension.** On an input of positive defect, [induct on the number of coordinates](../ZilberPink/AndreOort/Theorem.lean). Use an independent projection when the input has smaller generic orbit rank. Otherwise separate the sets of frozen coordinates. When projection to them is dominant, the [relevant special members lie in a common proper closed subset](../ZilberPink/HeckeExcessUniform.lean). A deficient projection uses induction. Outside the resulting proper closed subset, any remaining defect-zero member has to be a singleton CM optimum. Noetherian induction gives finiteness of the maximal members.

The constants are existential. See also [Binyamini, Remark 41](https://arxiv.org/pdf/2009.00892#page=31) for the strategy of averaging heights and subdividing near the cusp, [Habegger–Pila, Lemma 4.3](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=16) for the discriminant-based height bound, [Binyamini–Novikov on analytic interpolation](https://arxiv.org/abs/1605.04537), [Siegel on quadratic $L$-values](https://doi.org/10.4064/aa-1-1-83-86) and the [sources for the square and CM estimates](CM.md). These names identify mathematical precedents. No claim of priority or effectivity is made.
