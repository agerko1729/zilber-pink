# Reducing the conjecture to isolated optimal points

[Formal target](../ZilberPink/BKUStatement.lean) · [Equivalent tests](../ZilberPink/MovingPeriods/Isolated.lean) · [A modular case](MODULAR-SECTIONS.md)

**The equivalence is proved. Both arithmetic estimates remain open in general.** The coordinate formulation of [Baldi, Klingler and Ullmo, Definition 2.2 and Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) includes both the dimension and singularity tests for one pure weight and a proper period map at a connected neat integral level of finite index. The reduction below applies to that universal statement.

## Which systems remain?

Write $a(Y)$ for the generic Hodge orbit dimension, $m(Y)$ for the orbit dimension from connected monodromy and $p(Y)$ for the period dimension. The **source defect** is $e(Y)=a(Y)-\dim Y$. The notation $a(x)$ abbreviates $a(\{x\})$. A point $x$ of the base $B$ is optimal if $e(x)<e(Y)$ for every irreducible closed $Y$ of positive dimension containing $x$.

In `BKU.conjecture_iff_isolated_moving_arithmetic` it suffices to consider systems with all of the following properties.

- The base $B$ is smooth and irreducible, $n=\dim B>0$, and the polarizable integral variation has weight zero and rank at least four.
- The monodromy and generic Hodge Lie algebras agree, the monodromy Lie algebra has dimension equal to the rank of the variation, and no nonzero complex vector is killed by the monodromy Lie algebra. Monodromy acts trivially modulo four on the lattice.
- $a(B)=m(B)>n$ and $p(Y)=\dim Y$ on every irreducible closed $Y\subseteq B$.
- $e(Y)\ge e(B)$ whenever $\dim Y>0$.

The last condition is `BKU.OnlyPointDrops`. A point is then optimal exactly when $a(x)<a(B)-n$. Here “isolated” excludes positive-dimensional members of smaller defect. It asserts no discreteness in the classical topology. There is no properness assumption on these test systems.

## What would suffice?

One equivalent assertion is **Zariski non-density of optimal points for every system above**. Another is that the two [arithmetic conditions](../ZilberPink/GlobalCounts/Criterion.lean) below hold together on every such system.

1. After fixing finitely many complex coefficients, every field automorphism of $\mathbb C$ acting on the base carries optimal points to points of strict defect drop.
2. For each finitely generated field $K\subset\mathbb C$, there are $A,b$ such that the Lie projector denominator at each optimal point of finite chart degree $D$ over $K$ is at most $A(1+D)^b$. The degree is for the tuple of chart coordinates together.

The denominator is the least positive integer clearing the polarization-orthogonal projector onto the full Mumford–Tate Lie algebra on the integral endomorphism lattice. Under the first condition, over an enlarged coefficient field, an orbit consists of optima. Optima are countable, whereas a transcendental coordinate has uncountably many conjugates over this field. Applying the second condition to the entire orbit and using the [global subpower count](GLOBAL-COUNTS.md) bounds its size. The count then gives finiteness on this base. Conversely, the conjecture yields finite optima and hence both conditions. That argument gives no independent proof of either estimate.

## Removing a stationary summand

Let $C,W$ have the same pure weight on $B$, with $p_C(B)=0$ and $a_W(B)=m_W(B)$. If the source-optimal points for $C\oplus W$ on $B$ are Zariski dense, [`FrozenPower.density`](../ZilberPink/MovingPeriods/Stationary.lean) gives Zariski density for

$$
\bigoplus_{i=1}^k \mathrm{pr}_i^*W\quad\text{on }B^k,\qquad
k>\min\{a_C(B),\,\dim B+1\}.
$$

The conclusion uses the original base and system. The direct sum has rank $k\,\mathrm{rank}(W)$. Period dimension zero allows finite monodromy.

- Partition the initial dense set by a Lie ideal in the stationary factor. One class is dense. After freezing the fiber of $W$ at any point of this class, each point of the class is still optimal. Every positive-dimensional enlargement of a tuple from this class with even one constant projection then has strictly greater source defect.
- For each remaining projection split the factors according to whether their periods vary on it. Write $J,T$ for the sums of represented period factors with varying and constant periods there. On a common dense open, optimality along a $T$-period fiber gives $a_{C\oplus W}(x)-a_{C\oplus T}(x)< b$, where $b=a_J(B)-n+p_T(B)$.
- [Rank inequalities](../ZilberPink/MovingPeriods/JointRanks.lean) charge $a_C(B)$ only once. Alternatively freeze the first fiber. The first coordinate can exceed its threshold by at most $n$, and each other coordinate saves at least one. At the stated exponent, an enlargement with defect at most that of the tuple would have weak source defect $m-\dim$ below the sum of the thresholds. [Weak non-density](GEOMETRIC.md) puts all such members in a proper closed set for each of finitely many patterns. Dense tuples remain after deleting these sets.
- [Changes of level and weight](../ZilberPink/MovingPeriods/Powers.lean) use a dominant map with finite fibers and separate endomorphism variations. Density descends to the original power.

## Why a second base is needed

The [frozen-fiber criterion](MOVING-PERIODS.md#an-equivalent-test-on-whole-smooth-bases) has an induction hypothesis on smaller inputs. Given that hypothesis, nonfiniteness implies density. The power argument removes the frozen fiber. **For the choice $k=n+2$, the power itself fails `OnlyPointDrops`.** For $k\ge2$ the diagonal has dimension $n$ and defect at most $a(B)-n<k(a(B)-n)$ when $a(B)>n>0$. See `BKU.power_not_onlyPointDrops`.

Start a separate induction on dimension among weight-zero systems with $a(B)=m(B)$ and a dense union of strict drops. If the positive-dimensional drops are dense, after changes of level one finds a represented system with period dimension zero on a dense family of strict drops. [A cut across that family](../ZilberPink/MovingPeriods/Slicing.lean) gives a component with unchanged generic and monodromy orbit dimensions for the represented system. Source dimension decreases by one and strict drops remain dense. Otherwise delete the Zariski closure of the positive-dimensional drops. On a smooth open the remaining drops are optimal points. A further restriction, the moving adjoint and a change of level give the class listed above.

For quotient periods compare [BKU, Theorem 3.1 and Remark 3.2](https://arxiv.org/pdf/2107.08838#page=6) and [Klingler–Tayou, Proposition 3.3](https://arxiv.org/pdf/2504.00865#page=6). [BKU, Definition 5.5](https://arxiv.org/pdf/2107.08838#page=18) uses $m-p$ for weak optimality. The exponent bound above concerns source defect. [§8 of the manuscript](../../main.tex) separately uses fiber powers for changing the ground field and attributes that argument there.
