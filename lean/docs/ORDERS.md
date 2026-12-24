# Hodge height and the trace discriminant

[The global degree-weighted estimate](GLOBAL-COUNTS.md#the-global-bound) counts optimal and maximal atypical subvarieties by discriminant.

**Lean proves finiteness for bounded discriminants. The bound needed for Zilber–Pink remains open.** See the [conjecture and its scope](../THEOREM.md), the [statement and axiom checks](../CheckBKU.lean) and the [build instructions](../README.md#run-the-checks).

## A finiteness theorem

Fix a polarizable integral pure variation $V$ on a smooth irreducible complex quasi-projective base in the coordinate model. For a fiber at $x$ put

$$
E_x = \operatorname{End}_{\mathbb Z}(V_{x,\mathbb Z}),\qquad
O_x = \operatorname{End}_{\mathbb Z\text{-HS}}(E_x).
$$

Here $E_x$ has weight zero. The elements of $O_x$ are its integral endomorphisms of Hodge type $(0,0)$.

**Fix an abstract unital ring $R$ that is finitely generated as an abelian group. Only finitely many special subvarieties $Z$ have a point $x$ of maximal Mumford–Tate group dimension in $Z$ for which $R$ surjects onto $O_x$.** In particular one may prescribe the isomorphism class of $O_x$. The same finiteness holds for the optimal subvarieties of each closed input, using the defect $a(Z)-\dim Z$. Neither finiteness assertion requires a proper period map.

See [`finite_special_orderQuotients` and `finite_optima_orderQuotients`](../ZilberPink/HodgeHeight/Orders.lean). The ring consists of **Hodge endomorphisms of the fiber $E_x$**. Prescribing $\operatorname{End}_{\mathbb Z\text{-HS}}(V_x)$ alone is outside the statement. For the isolated points below, a finite list of possible rings for just one losing pair per point would suffice. Such a list is unknown.

## One invariant for every tensor format

For a $\mathbb Z$-basis $u_1,\ldots,u_m$ of the full order $O_x$ define

$$
\Delta(x)=\left|\det\big(\operatorname{Tr}_{E_x}(u_i u_j)\big)_{i,j=1}^m\right|.
$$

Use ordinary trace on $E_x\otimes_{\mathbb Z}\mathbb Q$. The trace in the regular representation of $O_x$ can differ. A complex basis of integral elements can generate a proper sublattice and give a larger determinant. Lean proves that a $\mathbb Z$-basis always exists and realizes the minimum. It also identifies the integral commutant of the point group acting on $E_x$ with the integral $(0,0)$ classes of $\operatorname{End}(E_x)$.

On any irreducible closed subvariety $Z$, the positive integer $\Delta(x)$ is the same at all points of maximal group dimension. Write $H(Z)$ for the [intrinsic Hodge height](PROJECTOR-HEIGHT.md). It bounds polarization lengths of integral vectors generating the complex spans of integral Hodge classes in prescribed tensor formats. For each fixed $V$ there are integers $A,B,p,q$ independent of $Z$ and of the maximal point $x$ such that

$$
H(Z)\le A\,\Delta(x)^p,\qquad \Delta(x)\le B\,H(Z)^q.
$$

[Proof of both bounds](../ZilberPink/HodgeHeight/Discriminant.lean) · [Integral basis and determinant](../ZilberPink/HodgeHeight/IntegralLattice.lean) · [Hodge interpretation](../ZilberPink/HodgeHeight/Commutant.lean)

The bounds have no compactness assumption. No numerical values of the constants are claimed.

## How the proof works

1. In [Grading](../ZilberPink/HodgeHeight/Grading.lean) compare the point group and the normalizer of an auxiliary rational Lie subspace $L$ containing the circle grading $D$. If $L$ gives the **exact** flag-orbit rank, the images of the commutator with $D$ agree for the two groups. In particular $[D,L]$ belongs to the point Lie algebra.
2. In [Trace](../ZilberPink/HodgeHeight/Trace.lean) the projected directions and their polarization adjoints preserve the Hodge tensor span in each format and weight. An integral trace pairing detects precisely the directions killing that span. In [ExactRank](../ZilberPink/HodgeHeight/ExactRank.lean) these directions include a nonzero multiple of $D$. Their common kernel consists of balanced vectors. Keeping the coordinates of the desired total weight recovers the required span. Clearing both projectors and taking short lattice vectors bounds $H(Z)$ polynomially in any clearing integer for the projector onto $L$. **Detecting a strict loss of unspecified size is insufficient for this comparison.**
3. Take $L$ to consist of the matrices whose infinitesimal conjugation actions commute with $O_x$. It contains the point Lie algebra and normalizes it because some integer multiple of the full Lie projector belongs to $O_x$. Hence it has exact rank. Short spanning elements of $O_x$ give short commutator equations in an orthonormal frame.
4. The ordinary trace Gram determinant clears the polarized projector onto the complex span of $O_x$. The adjugate identity applies because the polarization adjoint preserves that span. The [integral spanning estimate](../ZilberPink/PointBounds/Spanning.lean) gives short generators over $\mathbb C$. Conversely the full Lie projector controls these generators, and the ordinary traces of their products can be estimated after conjugating into orthonormal coordinates.
5. To prove finiteness for a fixed $R$, choose additive generators. Every product of two generators satisfies a monic integer polynomial. Its trace in a fixed-dimensional representation is bounded since its eigenvalues are roots of that polynomial. Under a surjection onto $O_x$, an independent subfamily of generator images spans $O_x\otimes_{\mathbb Z}\mathbb C$. Its Gram determinant bounds $\Delta(x)$ from above. This argument allows the representations to have **different** traces. Apply the [finiteness theorem at bounded intrinsic height](../ZilberPink/SmoothIntrinsicHeight.lean).

## Uniformity when monodromy is full on End(V)

Fix the smooth base, the lattice rank $r$, a cutoff $D$ and a closed input $A$. Allow the variation $V$, its single weight, polarization and integral lattice to vary. Require that the Lie algebras of algebraic monodromy and the generic Mumford–Tate group of $\operatorname{End}(V)$ agree. For each such $V$, take the special subvarieties of the base and the optima in $A$. In **both** sets retain only subvarieties of generic discriminant at most $D$. **The union is a finite set of subvarieties.** The result also holds with a surjection from a fixed ring $R$ as above in place of the cutoff.

This monodromy hypothesis holds for the [moving adjoint](../ZilberPink/MOFull.lean) and for any [weight-zero rank-three variation of positive period dimension](../ZilberPink/SpinFullMonodromy.lean), since full Lie monodromy [passes to endomorphisms](../ZilberPink/HiggsGermEnd.lean).

A quantitative version counts irreducible divisors on the base. Count each divisor once if **some** allowed $V$ has generic discriminant at most $D$ there and its orbit dimension drops by at least two there. For each $\varepsilon>0$ the count is at most $C(B,r,\varepsilon)D^\varepsilon$ for every real $D\ge1$. This uses the [divisor count for a fixed variation](../ZilberPink/Slicing/Count.lean). On a curve the divisors are points. Arbitrarily sparse infinite sets are compatible with such growth as $D\to\infty$.

[Proof of the union and counting theorems](../ZilberPink/HodgeHeight/Uniform.lean)

The key is a comparison at points. Suppose $V,W$ have the given rank, $\operatorname{End}(V)$ has full Lie monodromy, and a rational isomorphism of the local systems on $\operatorname{End}(V),\operatorname{End}(W)$ identifies their Mumford–Tate groups at $x$. Then

$$
\Delta_W(x)\mid \big(C\Delta_V(x)\big)^{r^4}
$$

for a positive integer $C$ depending only on the base and $r$. In the proof of uniform finiteness, [finiteness of loop characters](../ZilberPink/AACDeligne.lean) gives finitely many representatives. Full Lie monodromy identifies the Hodge decompositions on the endomorphism spaces for equal characters. This preserves orbit dimensions, hence specialness and the source defect. The divisibility transfers the cutoff to the representatives.

Three facts explain why the comparison needs no integral isomorphism.

1. Let $P$ be the polarization-orthogonal projector onto the complex span of $O_x$ inside $\operatorname{End}(E_x)\otimes_{\mathbb Z}\mathbb C$. The trace Gram determinant of absolute value $\Delta(x)$ clears $P$. Conversely, if $dP$ is integral then $\Delta(x)\mid |d|^{r^4}$. The order is saturated in an integral matrix lattice with unimodular trace pairing. Extend the dual basis to integral matrices and apply $dP$ to them. In the order basis the trace Gram matrix times their coefficient matrix is $dI$. Take [determinants](../ZilberPink/HodgeHeight/Index.lean).
2. For the double conjugation actions $g$ of the point group, $gP=Pg=P$, and $I-P$ belongs to the complex span of the differences $g-I$. These properties [determine the projector](../ZilberPink/HodgeHeight/ProjectorSpan.lean) even when the polarizations differ. Full Lie monodromy on $\operatorname{End}(V)$ puts $P$ in the complex span of the loops on $\operatorname{End}(\operatorname{End}(V))$.
3. Any complex linear map integral on loop matrices has a [uniform clearing integer](../ZilberPink/HodgeHeight/LoopTransfer.lean) on integral elements of their complex span. The trace pairing is nondegenerate there. A Gram determinant for a basis of loop matrices clears the trace dual, and there are only finitely many rational local systems to consider.

In the one-sided comparison $W$ can even be a single polarized fiber. The domain of the comparison must then have full Lie monodromy on the double endomorphism system. A rational change on that space must conjugate the point groups and carry every source loop matrix to an integral matrix. **Existence of such changes at arithmetic conjugates has not been proved.**

### Why arbitrary fixed summands are excluded

On a punctured complex line take a single full weight-zero moving system $V$ of rank six, generic orbit dimension two and period dimension one. For each selected $x$ adjoin the constant fiber $V_x$ to get a different system $W_x$. The new generic orbit has dimension four, but at $x$ its dimension is two. The singleton is a special subvariety, an optimum and a divisor with loss two. Each of the selected systems has finite optima in every closed input.

[The counterexample](../ZilberPink/HodgeHeight/Frozen.lean) finds **uncountably many distinct singletons** for which even the marked point group of $W_x$ is the same. Hence the order and its discriminant are the same. The proof discards the algebraic points and the strict orbit drops of $V$, both countable sets. It then uses countability of rational groups. This rules out dropping the monodromy hypothesis from the union theorem. It is consistent with finiteness for one fixed variation.

## Descent over the algebraic numbers

At a point of strict orbit loss on a subvariety, the additive rank of $O_x$ strictly exceeds its value at a point of maximal group dimension there. In a common local marking one order contains the other. Equal ranks would give equal complex spans, contradicting the exact rank calculation.

On an ambient model stable over $\overline{\mathbb Q}$, all special subvarieties descend to $\overline{\mathbb Q}$ if and only if at each strict orbit drop relative to the base, every automorphism fixing $\overline{\mathbb Q}$ pointwise takes $x$ to a point with order rank at least that at $x$. When descent holds, a path in the arithmetic envelope identifies the groups and integral orders at conjugate points. It preserves the discriminants. See the [descent proof](../ZilberPink/HodgeHeight/Descent.lean).

These automorphisms fix **every algebraic point**. The result gives no comparison between distinct algebraic conjugates over a number field. Even over a stable base, adding a fixed summand can [destroy descent](ARITHMETIC.md#two-counterexamples).

## The missing arithmetic bound

See [the isolated-point criterion](ISOLATION.md) for the moving factors, admissible inputs and the two sets of isolated exceptional points.

Fix the base, factor list and eligible irreducible input $Y$. Find a number $N$ such that for **every** indicated isolated point $x$ one can choose two factors $U,W$ from the list, allowing repetition, satisfying

$$
a_{U\oplus W}(x)<a_{U\oplus W}(Y),
\qquad \Delta_{U\oplus W}(x)\le N.
$$

The pair may depend on $x$. The bound may depend on the input. In [`OrbitLoss.conjecture_iff_isolated_discriminant`](../ZilberPink/HodgeHeight/Discriminant.lean) this requirement, quantified as in `IsolatedFactorTest`, is equivalent to the universal conjecture. A pointwise existence result for $N$ does nothing to establish this uniformity.

The traces above are ordinary Betti traces of products of integral endomorphisms. Lemma 2.2 of the [manuscript](../../main.tex) compares word traces modulo powers of two. An isomorphism of rational algebras need not preserve its order. A comparison at one prime leaves the index at other primes uncontrolled. These results do not verify the manuscript’s comparison between realizations in Lemma 2.2, its filtered descent in Lemma 5.4, or the construction on the total space in Proposition 7.1.

## A second approach using degree two

[Spectrum](../ZilberPink/HodgeHeight/Spectrum.lean) bounds the size of the Hodge tensors in *marked coordinates* from integral generators of a space $L$ satisfying **both** $D\in L$ and $[D,L]\subseteq\mathfrak g_x$, where $D$ is the grading operator and $\mathfrak g_x$ the point Lie algebra. [Volume](../ZilberPink/HodgeHeight/Volume.lean) applies this to the monomials of degree at most two restricted to the point group. Up to a scalar, conjugation by a similitude is a quadratic function of its entries. The linear span of those actions suffices to find a Lie subspace of exact rank. The argument does not require the group to be defined by quadrics.

For the scale $k>1$, `Jets.VolumeTest G 2 k 1` asks for an integral basis of the lattice of monomial restrictions and a complex Euclidean gauge in which the monomials have norm at most $k$. If their span has dimension $q$, the absolute determinant of the basis in that gauge must be at least $k^{-3q}$. The corresponding height and full Lie denominator bounds are polynomial in $k$ for a fixed reference polarization. The [jet sequence](../ZilberPink/MeasuredGroupHeight.lean) can use degree two alone for the volume hypothesis. The representative, arithmetic stability, growth and convergence hypotheses are still required. For each rational group some scale exists.

In `OrbitLoss.conjecture_iff_quadratic_volume` the equivalent test requires **one reference point $z$ and one scale $k>1$** for each eligible input and isolated set. At each $x$ in the set one must find a losing pair and an integral isometry from its reference lattice at $z$ to its lattice at $x$. After transporting the Hodge filtration at $x$ back along the isometry, its point group must pass the volume test at scale $k$. The pair and the isometry may vary with $x$. The uniform bound on $k$ remains open.

## Relation to earlier work

- [Baldi, Klingler and Ullmo, Conjecture 2.5](https://arxiv.org/pdf/2107.08838#page=4) give the target including the singular locus of the period image. [Cattani, Deligne and Kaplan](https://arxiv.org/abs/alg-geom/9402009) establish algebraicity of Hodge loci.
- [Jaswal, §§1–2 and Appendix A](https://hexagonmath.org/pdf/2612.00646v2) considers a related trace discriminant on the integral **Mumford–Tate Lie algebra** in the setting of abelian varieties. Here the lattice is the full integral Hodge endomorphism ring of $E_x$. No arithmetic estimates from that preprint are invoked.
- The [projector comparison](PROJECTOR-HEIGHT.md) deals with the full point Lie projector. The comparison here also allows auxiliary spaces of exact filtered rank.
- [Goel](https://hexagonmath.org/pdf/2612.05291v1#page=1) proposes a proof for geometric variations using period and tensor comparisons. That class consists of rational subquotients of tensor constructions on smooth projective families. None of those comparisons is taken as an axiom here.
