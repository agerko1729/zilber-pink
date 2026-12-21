# Hodge orbit dimensions under arithmetic closure

**Lean proves a contraction theorem. The uniform estimates for Zilber–Pink remain open.** The theorem applies to any polarizable integral pure variation on a smooth irreducible quasi-projective model stable over $\overline{\mathbb Q}$. It needs neither an arithmetic connection nor a proper period map.

For an irreducible closed $Y$, let $E(Y)$ be the smallest closed set over $\overline{\mathbb Q}$ containing $Y$, in the given model. It is irreducible. Write $a(Y)$ for the complex dimension of its generic Hodge orbit on $Y$, $e(Y)=a(Y)-\dim Y$ for source defect and

$$
\Delta(Y)=a(E(Y))-a(Y).
$$

Here the orbit is for the variation restricted to $Y$. The source defect uses the dimension of $Y$ itself. The [conjecture](../THEOREM.md) uses period dimensions, and its reduction to source optima is a separate theorem. A source optimum in an input has strictly smaller source defect than **every** strict irreducible enlargement in the input.

## Contraction and descent

For $Z\subseteq Y$, [Lean proves](../ZilberPink/BKUAnchorGain.lean)

$$
0\le a(E(Y))-a(E(Z))\le a(Y)-a(Z),\qquad
\Delta(Y)=\min_{x\in Y}\Delta(\{x\}).
$$

Even singular points satisfy the lower bound. The minimum holds [outside a countable union of proper closed subsets](../ZilberPink/BKUAnchorStrata.lean). Globally the points with gain at least any given integer form a countable union of special subvarieties. Countability gives no finiteness. Replacing $a$ by $e$ in the upper bound [fails on every positive-dimensional input](../ZilberPink/BKUAnchorDefect.lean). Choose $x$ with $E(\{x\})=E(Y)$ and $a(\{x\})=a(Y)$.

- A [special $Y$](../ZilberPink/BKUAnchorSpecials.lean) is defined over $\overline{\mathbb Q}$ if and only if it contains an algebraic point, equivalently a point of zero gain. For any $Y$, zero gain is equivalent to descent of **all** special subvarieties containing it.
- On an arithmetic input, the [optima among arithmetic competitors](../ZilberPink/BKUAnchorOptima.lean) are exactly the complex optima defined over $\overline{\mathbb Q}$. Indeed, enlarging an arithmetic member and then taking the envelope adds zero orbit dimension. The defect can only decrease at this last step.
- A [nonarithmetic complex optimum $Z$](../ZilberPink/BKUAnchorPoint.lean) in an arithmetic input satisfies $\Delta(\{x\})\ge\Delta(Z)>\dim E(Z)-\dim Z\ge1$ at **every** $x\in Z$. In every supplied arithmetic chart the [short jet test and the first-order test](FIELD.md) fail there for the canonical Lie projector of the point. A certificate of the indicated linear lift with allowance $\dim E(Z)-\dim Z$ at a single point suffices for descent of the optimum.

## Proof of the point inequality

1. Take a smooth dense piece of $Y$. Choose a [mark $y$](../ZilberPink/BKUAnchorMark.lean) with generic point group dimension, $a(\{y\})=a(Y)$ and $E(\{y\})=E(Y)$. In the double endomorphism variation, the [rational orthogonal projector](../ZilberPink/BKUAnchorProjector.lean) onto the point Lie algebra is fixed by the piece’s monodromy.
2. [Spread the piece](../ZilberPink/BKUAnchorSpread.lean) and use exactness on loops to transport the finite-orbit condition to nearby fibers. Given a nearby joint field conjugate of $(y,x)$, [lift it with nearby coefficients](../ZilberPink/BKUAnchorImages.lean). The automorphism may change while its two prescribed images stay fixed. The moved $x$ lies in the classical closure of the moved piece. No field automorphism is assumed continuous for the classical topology.
3. On the subspace of vectors with finite loop orbit, the fixed-part theorem gives compatibility with the Hodge tori. Transport a lattice basis of this rational subspace toward the endpoint. Continuity of the positive Weil norms gives only finitely many possible tuples in the endpoint marking. [One restriction recurs](../ZilberPink/BKUAnchorGraphFinite.lean), even if the integral changes on the entire fiber do not. Passing to the limit gives [one integral isometry](../ZilberPink/BKUAnchorGraph.lean) intertwining the tori on that subspace.
4. The joint point group preserves the rational graph of this restriction. The [kernel over the right factor](../ZilberPink/BKUAnchorKernel.lean) fixes the transported projector on the left. In the central marking its action normalizes the Lie algebra at $y$. [Nearby conjugates](../ZilberPink/BKUAnchorGeneral.lean) can carry maximal joint rank and include the required central Lie algebra. [Filtered projection](../ZilberPink/BKUAnchorIncrementKernel.lean) at the central flags bounds the left increment by the right one. The projections of the joint envelope have image closures $E(\{y\})$ and $E(\{x\})$. This gives [the desired inequality](../ZilberPink/BKUAnchorCompare.lean). Choosing a mark on $Z$ attaining its minimum gives contraction.

## Monodromy obstructions

[An increase of $a$](../ZilberPink/BKUAnchorSimpleGroups.lean) forces the connected algebraic monodromy on a smooth dense piece of $Y$ to be a **proper normal subgroup** of that on a smooth dense piece of $E(Y)$, at every mark on the smaller of two suitably chosen nested pieces. Thus a special $Y$ descends if there is no such enlargement. [Rational simplicity](../ZilberPink/BKUAnchorSimpleRational.lean) of the ambient monodromy Lie algebra suffices for maximal strict special subvarieties of positive period dimension. [Simplicity on the envelope](../ZilberPink/BKUAnchorSimpleEnvelope.lean) is tested on a smooth dense open invariant under field automorphisms fixing $\overline{\mathbb Q}$. It removes maximality in positive period dimension.

At any mark on the chosen piece, [a quantitative bound](../ZilberPink/BKUAnchorCentralizerBound.lean) uses the centralizer of its monodromy Lie algebra. Intersect this centralizer with the ambient generic Lie algebra and with the piece’s generic Lie algebra. The difference of their ranks modulo the flag stabilizer bounds $\Delta(Y)$ from above. In particular [a scalar centralizer suffices for zero gain](../ZilberPink/BKUAnchorCentralizer.lean). Positive gain forces [at least that many independent integral endomorphisms](../ZilberPink/BKUAnchorCentralizerDirections.lean) with finite orbits under the piece’s monodromy, modulo the flag stabilizer and the piece’s generic Lie algebra. This argument has no height bound.

## Products

On the $n$th ordinary power, use the direct sum of the pullbacks from its $n$ slots with the joint Hodge torus. For $n>0$, [the diagonal and one projection](../ZilberPink/BKUAnchorPower.lean) give

$$
\Delta_n(Y^n)=\Delta(Y).
$$

Here the envelope is taken **after** forming $Y^n$. It can be smaller than $E(Y)^n$.

### What one arithmetic power controls

Write $s(Z)=a_2(Z^2)-a(Z)$ for the [moving slope](../ZilberPink/BKUAnchorFiberRanks.lean) and $b(Z)=s(Z)-\dim Z$. Here weak optimality in a closed input $A$ means $b(Z)<b(C)$ for **every** strictly larger irreducible $C$ inside $A$. Every source-defect optimum is weakly optimal by [the defect condition](../ZilberPink/SlopeMonodromyOptimal.lean).

For any weak optimum $Z$ in its own envelope, [the fiber theorem](../ZilberPink/BKUAnchorFiberEnvelope.lean) identifies $Z$ as an irreducible component of the last-slot fiber of $E(Z^{n+1})$ over **each** tuple in $Z^n$, for $n\ge 1$. This applies to weak optima inside any arithmetic input. The [dimension and defect identities](../ZilberPink/BKUAnchorFiberDimension.lean) are

$$\dim E(Z^{n+1})=\dim E(Z)+n\dim Z,\qquad e_{n+1}(E(Z^{n+1}))=e(E(Z))+n b(Z).$$

In particular the arithmetic dimension gain of $Z$ is bounded by that of **every** irreducible subvariety it contains. [For fixed $Z$](../ZilberPink/BKUAnchorFiberConjugates.lean), there are uniformly finitely many of its field conjugates through each point. This does not require the arithmetic estimate.

Write $X$ for the base. For a fixed arithmetic input $A$, suppose that on the joint power of order $N>a(X)$, the optima **among arithmetic competitors** inside $A^N$ are finite. Then [finitely many arithmetic correspondences](../ZilberPink/BKUAnchorFiberPower.lean) suffice for all weak optima in $A$. For each $Z$ and each $x\in Z$, one of these correspondences has $Z$ as a component of its fiber at $x$. Indeed choose an arithmetic optimum $T$ above $E(Z^N)$ of no greater defect. Freeze the successive prefixes of its projections at $(x,\ldots,x)$. If every component containing $Z$ is strictly larger, [the defect increments](../ZilberPink/BKUAnchorFiberPrefix.lean) sum to at least $N(b(Z)+1)$. The envelope has defect at most $Nb(Z)+a(E(Z))-s(Z)$, which is strictly smaller.

The [uniform bound](../ZilberPink/BKUAnchorFiberUniform.lean) counts all the weak optima and their conjugates through any one point, with the same bound for every point. It does **not** bound the total number of optimal points. The diagonal is one arithmetic correspondence whose fibers already exhibit every singleton.

## Two open estimates on rational bases

[The rational point problem](POINTS.md) is equivalent to the algebraic-point [pair estimate](FACTORS.md) together with either of the following estimates. These equivalences use no comparison axioms. To reach the general conjecture by this route, one also needs either [integrality of loop traces for arithmetic conjugates of normalized punctured-line realizations](COVERS.md) or [moving realizations](ARITHMETIC.md). All these premises are open here. The direct equivalence with the **complex** pair estimate in [the main theorem](../THEOREM.md) needs none of them.

### One power of a fixed system

For a list $l$ of points, viewed jointly as a point of the corresponding power, write

$$
\varepsilon(l)=\Delta_{|l|}(\{l\})-\dim E(\{l\}).
$$

This number [depends only on the set of entries](../ZilberPink/BKUAnchorSelect.lean). The orbit gain and envelope dimension separately increase weakly on adjoining entries. On lists of [optimal singletons](../ZilberPink/BKUAnchorTupleOptimal.lean), the joint singleton is optimal on the whole power and the joint excess is nonnegative. It vanishes exactly for arithmetic tuples.

**Open estimate.** For each [embedded weight-one system](../ZilberPink/EmbeddedSystem.lean) on a principal affine open over $\mathbb Q$, there is an integer $n>0$ such that **every** list $l$ of $n$ optimal points satisfies $\varepsilon(l)<n$. Here optimality for the individual singletons is on the whole base. Repetitions are allowed. The arity can depend on the system. [Lean proves the equivalence](../ZilberPink/BKUAnchorOneArity.lean).

Why would one arity suffice? Fix any reference list $l$. Appending an optimal point $x$ [cannot decrease the excess](../ZilberPink/BKUAnchorTuple.lean). Assuming the arithmetic estimate, only finitely many such $x$ can leave it unchanged. Indeed the same principle applies to [optima in a fiber](../ZilberPink/BKUAnchorMinimum.lean) of any equivariant regular map $f\colon A\to B$ between stable models, when the source variation $W$ has the pullback of the target variation $V$ as a local Hodge representation. For an arithmetic input $C$ and a source optimum $Z$ in $C\cap f^{-1}(t)$,

$$
e_W(E(Z))-e_W(Z)\ \ge\ e_V(E(\{t\}))-a_V(\{t\}).
$$

The [fiber dimension inequality and contraction](../ZilberPink/BKUAnchorRelative.lean) prove this bound. Equality forces $E(Z)$ to be optimal among arithmetic competitors inside $C\cap f^{-1}(E(\{t\}))$, with $Z$ a component of its fiber at $t$. Thus finiteness on that one arithmetic input suffices to count the equality cases. Apply this with $f$ forgetting the new slot and $Z=\{(l,x)\}$.

If there were infinitely many optimal points, one could [choose lists of arbitrary length](../ZilberPink/BKUAnchorChoose.lean) with distinct entries and at least unit growth of excess at every step of **every subsequence in the order of selection**. At each step only finitely many choices are excluded. Conversely, finiteness [bounds the joint orbit gain on every power](../ZilberPink/BKUAnchorSaturation.lean) by the gain of a list of all the optimal points. Indeed each tuple comes from that list by selecting slots. No uniform numerical bound is obtained. The formula for $Y^n$ does not control tuples of distinct points in this argument.

### The remaining points on a complex input

Take a complex input $Y$ on a principal open over $\mathbb Q$, with one of the short lists of irreducible moving factors in the [estimate](../ZilberPink/BKUAnchorEstimate.lean). The list has no repetitions and at most $2(\dim E(Y)+1)$ members. Lists in which all simple monodromy ideals are rational and three-dimensional are [already covered](../ZilberPink/PairProjectorResidual.lean). Use the sum to compute $a$ and $e$. Among the points $x\in Y$ with $a(Y)-a(\{x\})>\dim E(Y)$, retain only those satisfying

$$
e(T)\ge e(E(Y))\qquad\text{for every }E(\{x\})\subseteq T\subseteq E(Y).
$$

**Open estimate.** Bound the projector denominators of some pair certifying a strict drop relative to $Y$ at each retained point, uniformly in $x$ for the given input and list.

[It suffices to test arithmetic $T$](../ZilberPink/BKUAnchorPartition.lean). Indeed $T$ contains an arithmetic member, so taking its envelope adds zero orbit dimension. The points excluded by the test have a [uniform denominator bound](../ZilberPink/BKUAnchorArithmeticBound.lean) if the arithmetic optima on $E(Y)$ are finite. Cover the strict arithmetic drops by those optima and intersect with $Y$. Contraction forces an orbit drop on each of the finitely many components. [Every remaining point](../ZilberPink/BKUAnchorResidual.lean) satisfies

$$
\Delta(\{x\})-\Delta(Y)>\dim E(\{x\}).
$$

There is no proof that the remaining set is empty. Independently, the algebraic-point estimate is [equivalent to finiteness of maximal complex defect drops containing a strict algebraic point drop](../ZilberPink/BKUAnchorOptimaTest.lean) in the indicated tests.

## Orbit dimensions after restriction to a sublist

Let $V$ locally represent $U$, for instance by projection onto a sublist of a joint variation. Write $\kappa(Z)=a_V(Z)-a_U(Z)$. The strictness of the Hodge representation gives $0\le\kappa(Z)\le\kappa(Y)$ for $Z\subseteq Y$. Let $E_Z$ denote the smallest closed subvariety over the algebraic numbers containing $Z$ in a stable model. If the special subvarieties of $U$ are defined over the algebraic numbers, then $a_U(E_Z)=a_U(Z)$. Thus the envelope gain of $V$ is $\kappa(E_Z)-\kappa(Z)$ and grows by at most $\kappa(Y)-\kappa(Z)$ on passing from $Y$ to $Z$. On an arithmetic input $Y$, every complex source-defect optimum descends if $\kappa(Y)\le 1$. This identifies two sets of optima without asserting their finiteness. See [the rank argument](../ZilberPink/BKUBalanceRank.lean).

For a [residual point](#the-remaining-points-on-a-complex-input) $x$ on **any** irreducible complex input $Y$, put $c=a_V(Y)-a_V(x)-\dim E_Y>0$. Then $\dim E_x\ge 1$ and

$$
\max\{\dim E_x,\ \dim E_Y-p_U(E_Y)+p_U(E_x)\}+c
\ \le\ \kappa(Y)-\kappa(x).
$$

Indeed one can enlarge $E_x$ maximally in $E_Y$ at unchanged $U$-orbit dimension. The [relative fiber inequality](../ZilberPink/CodimensionTestFiber.lean) gives the dimension lower bound. Taking the envelope again preserves this orbit dimension. Apply the residual defect inequality to the enlargement and the rank increment inequality to its inclusion in $E_Y$. In particular the residual test is empty whenever $\kappa(Y)\le\max\{1,\dim E_Y-p_U(E_Y)\}$. See [the dimension estimates](../ZilberPink/BKUBalanceFiber.lean) and [the application to a full ternary sublist](../ZilberPink/BKUBalanceTernary.lean). Neither finiteness of optima nor an algebraic period factor is needed here.

There is also an estimate for **all** complex source-defect optima $Z$ in $Y$, even without arithmeticity for $U$ or the base. Enlarge $Z$ inside $Y$ at constant $U$-orbit dimension and use strict optimality if the enlargement is proper. This gives

$$
 \dim Y-p_U(Y)\le\dim Z-p_U(Z)+\max\{0,\kappa(Y)-\kappa(Z)-1\}.
$$

In particular if $\kappa(Y)\le1$, an optimal singleton forces $p_U(Y)=\dim Y$. See [the optimality bound](../ZilberPink/BKUBalanceOptimal.lean).

### When a denominator bound is uniform

Under the arithmetic-special hypothesis on $U$, for $c>0$ outside $0<\dim E_x<\kappa(Y)-\kappa(x)$, the envelope $E_x$ itself has smaller $V$-source defect than $E_Y$. There is one pair denominator bound for all points of $Y\cap E_x$ when $V$ is the joint variation. The bound can depend on $E_x$. Finiteness among arithmetic competitors for $V$ on $E_Y$ gives a uniform bound outside this support. See [the support](../ZilberPink/BKUBalanceSupport.lean) and [the denominator bounds](../ZilberPink/BKUBalanceBounds.lean).

[An alternative](../ZilberPink/BKUBalanceFinite.lean) uses finiteness for $U$. With $\kappa(Y)\le1$, one bound covers every point with $c>0$ except possibly in one case. In that case both $Y$ and $x$ are arithmetic, $p_U(Y)=\dim Y$, $c=1$, $\kappa(Y)=1$, and $\kappa(x)=0$. This bound requires no finiteness assumption when $U$ has full monodromy Lie algebra, rational ternary moving ideals with nonzero rational null vectors, and ambient orbit dimension at most two on an algebraic principal open. The proof combines the arithmetic-special theorem with the [split ternary finiteness theorem](../ZilberPink/MatchSpinSmall.lean). [The period gap bound](../ZilberPink/BKUBalancePeriod.lean) handles all large losses if $\kappa(Y)\le\dim E_Y-p_U(Y)$ and $U$ has finite optima on $Y$. It does not require arithmetic specials for $U$. In each denominator estimate the pair of summands may vary with the point and may repeat a summand.

[The change in gain on adjoining a summand](JOINT.md) is at most its orbit dimension on the envelope minus its monodromy contribution on the subvariety. The same guide gives a [criterion from one power](JOINT.md#one-power-for-all-complex-inputs) for all complex closed inputs. [Descent for domains of dimension at most one](TORI.md) gives unconditional equality on taking envelopes in that class.

For a sum of pullbacks from arbitrary smooth targets there is a further [descent criterion using the separate image closures](CORRESPONDENCES.md#arithmetic-descent-with-unchanged-projections).

## Relation to earlier work

[Saito and Schnell, Theorem 1 and §2.1](https://arxiv.org/pdf/1408.2488#page=1) prove descent from one $k$-rational point on an irreducible component of the weight-zero Hodge locus in the base, using a spread. They allow algebraically closed fields $k$ of finite transcendence degree. Here the field is $\overline{\mathbb Q}$, and the proof compares orbit gains at arbitrary points. [Klingler, Otwinowska and Urbanik, Definitions 1.9–1.10, Theorem 1.12(a) and Corollary 1.13(a)](https://arxiv.org/pdf/2010.03359#page=4) give the weakly non-factor and simplicity criteria. They use normalizations and in the corollary a simple adjoint generic Mumford–Tate group. Their positivity test is nontrivial connected monodromy. The Lean statements use dense smooth pieces and rational monodromy Lie algebras. [Positive period dimension implies nonzero monodromy Lie algebra](../ZilberPink/BKUAnchorSimple.lean) on the piece. The identification with monodromy on a singular normalization is outside these results. No specialness of field conjugates or absoluteness of Hodge classes is asserted.

For filtered ranks under projection compare [Effective Zilber–Pink for mixed Shimura varieties, Lemma 6.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L1544-L1593). For the use of powers and moving defects see the [power argument and its sources](POWERS.md). The estimates from the comparison preprints have no axiomatic status here. [Inspect the declarations and their dependencies](../THEOREM.md#inspect-the-actual-types).
