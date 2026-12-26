# Modular intersections given by powers of linear forms

[Dimension and finiteness](../ZilberPink/ModularSections/Dimension.lean) · [Projector estimates](../ZilberPink/ModularSections/Arithmetic.lean) · [Examples](../ZilberPink/ModularSections/Examples.lean)

**Unconditional in the class below.** The denominator estimate applies up to and including the threshold $k-d$. On each input $Y$ the maximum Hodge orbit dimension is $k$. Points at the threshold $k-d$ are Zariski dense in $Y$. Those strictly below it form a finite subset of $Y$.

## The inputs

Use the joint Legendre variation on $L^k$, where $L=\mathbb C\setminus\{0,1\}$. Write $j_i$ for the classical modular invariant in slot $i$. A point has Hodge orbit dimension $a(x)$ equal to the number of distinct non-CM isogeny classes among its slots. The formal relation between two slots is a match of periods by a rational matrix of positive determinant. No identification with algebraic isogenies of a family of elliptic curves is needed or proved here. A fixed-determinant correspondence allows imprimitive integral matrices.

Take integers $0<d\le k$ and positive exponents $b_i$ with $b_i>d\,b_j$ for $j<i$. Consider $d$-dimensional irreducible closed $Y\subseteq L^k$ such that every point of $Y$ satisfies

$$
j_i = \ell_i(t)^{b_i}\quad (0\le i<k)
$$

for some $t\in\mathbb C^d$, where the $\ell_i$ are fixed rational linear forms and every $d$ of them are independent. A more general condition, `Rule.Fits`, only requires complex roots with fixed rational linear recovery formulas from any $d$ distinct slots. No global choice of roots is needed.

## Conclusions

- The generic orbit dimension $a(Y)$ is $k$. Each positive-dimensional irreducible closed $Z\subseteq Y$ satisfies $a(Z)-\dim Z\ge k-d$. The union of **all** strict source defect drops in $Y$ is finite.
- For every point satisfying the equations with $a(x)\le k-d$, all its Legendre parameters are algebraic. The denominator of the orthogonal projector onto the full Hodge Lie algebra is bounded by a polynomial in the joint field degree over $\mathbb Q$ of those parameters. The constants depend only on the rule. This statement needs neither optimality nor a choice of $Y$.
- On $Y$, points with $a(x)=k-d$ are Zariski dense, even if any specified $d$ slots must have CM. Thus finiteness of the strict locus alone could not supply the denominator bound on this boundary.
- For **any** regular map from a smooth coordinate model into $L^k$, `Rule.relative_denominator` applies at points whose images satisfy `Rule.Fits` and have orbit dimension at most $k-d$. It bounds the pulled-back projector denominator polynomially in the finite degree of the source chart over any fixed finitely generated field. The constants may also depend on the map and field.
- If the map has finite fibers and dense image in $Y$, and $d<k$, its moving adjoint satisfies both [arithmetic tests](MOVING-POINTS.md) on the whole base. The adjoint estimates follow from finiteness at optimal points. The direct boundary estimate above is for the joint Legendre system and its pullbacks.

Each point of $Y$ is isolated in the fiber of projection onto the invariants in any $d$ slots (`Rule.isolated_projection`). A [separate finiteness theorem](../ZilberPink/ModularSections/Fibers.lean), `Recurrence.finite_projection`, applies to an arbitrary complex input. It counts optimal points isolated by specified invariant coordinates satisfying the recovery and CM or Hecke conditions with total exponent ratio strictly below one. The other coordinates can be transcendental.

For arbitrary irreducible closed $Z$ inside $Y$, finiteness of strict drops measured against the defect of $Z$ remains unproved. The result also leaves open the singularity clause of atypicality and arbitrary powers of an input.

## Proof

Call a slot redundant at a point if it has CM or if a lower-index slot represents the same non-CM class. There are $k-a(x)$ redundant slots. When at least $d$ are redundant, use $d$ of them as pivots for the recovery formulas. For each non-CM pivot $i$ choose a partner $j(i)<i$. Then

$$
\theta=\sum_{i\ \mathrm{non\text{-}CM\ pivot}}\frac{b_{j(i)}}{b_i}<1.
$$

[Logarithmic heights](../ZilberPink/ModularSections/Heights.lean) of the roots obey a contraction. If $H$ is their largest height, linear recovery bounds $H$ by the sum of pivot heights and a constant. Height comparison along a correspondence bounds that sum by $\theta H$ plus an error.

1. For fixed determinants and algebraic constant pivots the error is bounded. A constructible coordinate image with infinitely many values would contain algebraic values of arbitrarily large height, contradicting the bound after specialization. [Finiteness of fixed fibers](../ZilberPink/ModularSections/Fibers.lean) extends to arbitrary complex constants. For positive-dimensional members, project to enough additional free slots to fill out the $d$ pivots. Finite fibers bound dimension by the number of those slots.
2. At a point with $a(x)\le k-d$ fix its CM values and determinants. The finite fiber is defined over algebraic numbers, so the point parameters are algebraic. Allow the relations to vary again. The CM and Hecke height estimates make the error an arbitrarily small multiple of $H$ plus a subpower of the largest individual field degree of a $j$-invariant. Absorb the multiple of $H$.
3. The [modular height and counting results](MODULAR-INDICES.md) give finiteness for optimal points. Every strict drop on $Y$ is an optimal singleton by the dimension bound. Independently, the height bound controls the correspondence indices and hence the projector denominator, even at equality.

## Nonempty examples

Fix $d>0$, $k\ge d+2$, and $N\ge d$. Evaluate a polynomial of degree $<d$ at $0,\ldots,k-1$ and raise its value at $i$ to $(N+1)^i$. Vandermonde interpolation gives the recovery formulas. Properness in the classical topology and finite fibers give one irreducible $d$-dimensional lift reaching the entire invariant image. Its connected monodromy orbit has dimension $k$.

For $d=2$, $k=4$, $N=2$ the invariants are

$$
s,\quad (s+t)^3,\quad (s+2t)^9,\quad (s+3t)^{27}.
$$

The zero polynomial gives a CM point. Each constant $N$-th root of unity gives a distinct rank-one drop, since such an invariant cannot be CM. All slots then have *equal* invariants. Increasing $N$ changes the input, so the number of drops can grow at fixed $d,k$. This example gives no lower bound on Hecke indices. Smoothness of the lift is not asserted.

## Earlier work

For asymmetric curves compare [Habegger and Pila, Theorem 1 and §4](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=2). For algebraic curves through the simultaneous cusp compare [Daw and Orr, Theorem 1.3](https://arxiv.org/pdf/2208.06338#page=2). For height comparison under isogeny see [Pazuki, Theorem 1.1](https://arxiv.org/pdf/1611.01094#page=1). [Goel’s geometric VHS preprint, Theorem 1.1](https://hexagonmath.org/pdf/2612.05291v2#page=2), proposes a result for a broader geometric class and [enumerates the hypotheses of its Lean deductions](https://hexagonmath.org/pdf/2612.05291v2#page=1). The [curve guide](COMMON-POLE.md#relation-to-earlier-work) and [scope review](../SCOPE.md#examples-and-sources) discuss related results and broader Shimura formalizations. The Lean proof uses this project's [elliptic](ELLIPTIC.md), [CM](CM.md) and [counting](GLOBAL-COUNTS.md) estimates. No external theorem about Shimura varieties is assumed as a Lean axiom.
