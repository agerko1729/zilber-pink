# Zilber–Pink for polynomial modular invariants

The [result for arbitrary complex rational functions](RATIONAL-CURVES.md) covers all polynomial examples on this page. This earlier, simpler proof gives a point-independent bound in a family where the classical modular invariants $j_i$ depend on one complex parameter. It proves finiteness of the maximal atypical subvarieties for the associated variations, including those of period dimension zero.

[Proper period maps and projector bound](../ZilberPink/CommonPole/Conclusion.lean) · [Parameter finiteness](../ZilberPink/CommonPole/Finiteness.lean) · [Complex translations](../ZilberPink/CommonPole/Complex.lean) · [Fixed factors](../ZilberPink/CommonPole/Fixed.lean)

## Examples and scope

Take $(j_1,j_2,j_3)=(t,t^2+3,t^4+t/2)$. There are only finitely many $t\in\mathbb C$ where the three coordinates occupy at most one non-CM Hecke class. This includes one CM value with the other two related by a Hecke correspondence. CM means complex multiplication. The test places no upper bound on the correspondence index. The three projection degrees are $1,2,4$, so this example also falls under the [asymmetric curve theorem of Habegger and Pila](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=2).

In general, fix $d\ge 1$ and $\ell\in\mathbb Q^\times$. For each varying coordinate take a polynomial $P_i\in\mathbb Q[X]$ of degree $d m_i$ and leading coefficient $\ell^{m_i}$, with $m_i>0$. Taking $d=\ell=1$ allows **all monic rational polynomials of positive degree**, with no equality of degrees required.

* For $k$ distinct varying polynomials, only finitely many $t$ give at most $k-2$ non-CM classes. See `finite_loss_parameters`. CM entries contribute no class. Two non-CM entries belong to the same class when their upper half-plane periods are related by a rational fractional linear map of positive determinant.
* For the locus theorem one may repeat coordinates, adjoin **arbitrary complex constants** and use $P_i(t+b_i)$. Each difference $b_i-b_j$ must be rational or transcendental. For example, the shifts $0,\theta,\theta+1/2$ are allowed for transcendental $\theta$. The constants can have any relations among themselves. The loss is measured relative to the **generic** orbit dimension. A repeated or CM constant can lower that dimension everywhere.

## What is finite?

The base is a smooth irreducible quasi-projective coordinate model. At each point the $j$-values of an elliptic sum must admit a simultaneous parameter $t$. Neither a regular choice of $t$ nor a global Legendre lift is needed. The statements also apply to systems with the **same pointwise orbit dimensions** as this sum. The rank formula for the sum itself is [proved in the base library](../ZilberPink/EllipticFactorTuple.lean).

`BKU.polynomial_modular` gives finitely many maximal atypical members and an atypical locus strictly smaller than the base at each admissible arithmetic level with a proper period map. It tests actual period images, including the case where the whole image of a special subvariety lies in the singular locus of the ambient image. The analytic formulation using reduced period closures holds after every regular pullback. There may be infinitely many smaller atypical members.

`PairProjector.polynomial_modular` gives an instance of the [open estimate](../THEOREM.md#uniform-projector-bounds-for-pairs). For a fixed list of systems of one weight and irreducible input $Y$, **one denominator bound works at every point** where the total orbit dimension drops by more than $\dim Y$. Some pair of list members, possibly equal, has a rational Lie subalgebra certifying a strict drop. The pair and certificate may vary with the point. Neither the bound nor the finite exceptional set is computed.

## Why two matches suffice

For distinct varying coordinates, a loss of at least two classes has a witness among at most four slots. The possibilities are two CM entries, a CM entry and a matched pair, or two matches. The two matches may share one endpoint. Index $N$ allows *any* integral period matrix of determinant $N>0$, including imprimitive matrices.

1. [Rescale the parameter](../ZilberPink/CommonPole/Finiteness.lean). The invariants take the form $A_i(t)/D^{m_i}$ with monic integer $A_i$ of degree $d m_i$ and one nonzero integer $D$. [Two distinct nonconstant complex polynomials](../ZilberPink/CommonPole/PolynomialGraphs.lean) satisfy a fixed-index correspondence at only finitely many parameters. The same file treats two CM entries.
2. [Compare periods at infinity](../ZilberPink/CommonPole/Infinity.lean). Taking roots of the nomes gives periods with the same leading logarithm. Their differences have rational Taylor coefficients after scaling by $2\pi i$. [Eliminate the quadratic terms](../ZilberPink/CommonPole/Matrices.lean) in the two matrix equations. This bounds $|\sigma t|$ by $F(1+\max(N,M))^2$ at every conjugate, where $N,M$ are the two least indices. The [case with a CM entry](../ZilberPink/CommonPole/Singular.lean) uses a principal CM conjugate.
3. Discard the finite sets of matches of index at most the product of the corresponding weights. For an integral parameter, apply the [elliptic height bound](ELLIPTIC.md) to the larger index and absorb the logarithm. At a finite place where $t$ has a pole, pass to [Hecke neighbors](../ZilberPink/CommonPole/Ramification.lean) of the same pole order. The least index **between the neighbors** is a prime power squared. Their relative difference controls ramification. In either case there is a positive integer $b$ with $bt$ integral. The denominator $b$, all $|\sigma(bt)|$ and both least indices are bounded by a polynomial in $[\mathbb Q(bt):\mathbb Q]$.
4. [Monodromy](../ZilberPink/CommonPole/Monodromy.lean) rules out polynomial identities among the period functions on a varying analytic germ. To bound the degree, distribute conjugates across [interior and cusp charts](../ZilberPink/CommonPole/Galois.lean). The two incidence equations save two powers of the interpolation degree. Taylor approximation costs one. A sufficiently large sample forces integer minors to vanish. [Iterate on subsets of the eight matrix entries](../ZilberPink/CommonPole/Counting.lean) until the relation would be a nonzero constant vanishing on a nonempty subsample. This bounds the degree. A finite union of fixed-index tests now suffices.

## Complex parameters and fixed factors

`FixedSlots.translated` proves `ArithmeticSlices f`, the common input to both the proper-map conclusion and the projector estimate. This condition asks for finite optima only on subvarieties of dimension at most one in three or four selected slots, defined over $\overline{\mathbb Q}$ with full generic orbit dimension. The base library handles the other cases by its modular [curve criterion](../ZilberPink/HeckeSurfaceInvariants.lean). The result gives finite optima on **every closed subset** of the [Legendre lift](../ZilberPink/CommonPole/Curves.lean).

* **Translations.** For a subtuple with all coordinates varying, choose a point of the arithmetic curve with all $j$-values algebraic. Each argument $t+b_i$ is algebraic there. The differences of the shifts are therefore rational by hypothesis. Translating the common parameter once recovers rational polynomials. This argument does not require the original base to be arithmetic.
* **Constant coordinates.** A constant on such an arithmetic curve is algebraic. Full generic rank excludes a CM constant and a generic match between two slots. A match at an exceptional point between a fixed invariant and a varying one bounds the height of the latter logarithmically in its degree. The [scalar version](../ZilberPink/PointBounds/ScalarHeight.lean) of the [curve count](COUNTING.md#elliptic-sums-on-curves) then gives only finitely many loss-two points with those matches. Otherwise deleting the constant subtracts one from both the generic and the point ranks. The proof separates triples from disjoint pairs in four slots.

The [height estimate](../ZilberPink/CommonPole/HeckeHeight.lean) for two algebraic invariants $x,y$ in a correspondence of positive determinant $N$ is

$$
|h(y)-h(x)|\le C+12\log N .
$$

Here $h$ is absolute logarithmic Weil height and $C$ is absolute. Integral equations transport the discriminant ratio and the target invariant together to each conjugate. The product formula cancels the ratio. With the [least-index estimate](ELLIPTIC.md), it yields $h(y)\le C_x(1+\log[\mathbb Q(y):\mathbb Q])$ for fixed algebraic $x$. [Pazuki, Theorem 1.1(1)](https://arxiv.org/pdf/1611.01094#page=1) proves the classical isogeny inequality with explicit constant $9.204$. Lean supplies no numerical constant.

[`FixedSlots.two_moving`](../ZilberPink/CommonPole/Fixed.lean) proves finite optima on any irreducible curve with regular Legendre parameters when at most two modular invariants vary. It needs no polynomial description. `FixedSlots.moving_iff` reduces finiteness on **all** ordinary modular curves to the two arithmetic tests with all three or four selected coordinates moving. Those tests remain open here for arbitrary curves. So does the estimate for general variations.

## Relation to earlier work

[Habegger and Pila, Theorem 1 and Lemma 4.2](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=14) treat asymmetric curves, allow constant coordinates and use heights to bound field degrees from below. The present proof of the fixed-coordinate criterion also uses the height comparison along a correspondence.

For curves defined over $\overline{\mathbb Q}$ passing through $(\infty,\ldots,\infty)$ in their projective closure, [Daw and Orr, Theorem 1.3](https://arxiv.org/pdf/2208.06338#page=2) prove the classical unlikely-intersection conclusion under the usual exclusion of containment in a proper special subvariety. Their Theorem 1.4 treats lines defined over $\overline{\mathbb Q}$, including constant coordinates under the same exclusion. Our result on distinct rational polynomials is a formal proof in a narrower class. [Papas](https://arxiv.org/abs/2611.39180) treats arbitrary curves in $Y(1)^3$ in the classical problem. See also [Klingler and Tayou](https://arxiv.org/abs/2504.00865) on transcendental inputs and [Gaudron and Rémond](https://ems.press/journals/cmh/articles/12625) on isogeny bounds. The Lean index bound concerns matrices relating periods. It does not construct an algebraic isogeny over a specified field.

[OpenAI’s Shimura formalization](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean) addresses effective bounds and listing. [Goel, Theorem 1.1](https://hexagonmath.org/pdf/2612.05291v1#page=2) claims strong Zilber–Pink for tensor subquotients of smooth projective cohomology. His [Lean interfaces](https://github.com/david44hello/paper_strong-zilber-pink-geometric-variations-hodge-structure/blob/2e111bce46efd8f1710ac69030d7a1a8b0a6f0de/lean/GeometricHodgeZP/Defs/GeometricInterfaces.lean#L230-L282) take orbit-dimension invariance and arithmetic comparison estimates as inputs. Neither library is imported here.
