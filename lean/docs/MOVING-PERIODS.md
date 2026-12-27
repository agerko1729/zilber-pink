# Orbit dimensions and the remaining point estimates

The [criterion without a frozen fiber](MOVING-POINTS.md) uses the results below to test only isolated points of fully moving systems.

[Formal conjecture](../ZilberPink/BKUStatement.lean) · [Types and axioms](../CheckBKU.lean)

**The general conjecture remains open here.** The results below prove emptiness of the full atypical family when the periods fill the moving orbit, finiteness in certain other cases, and a reduction of the general conjecture to two arithmetic tests.

For an irreducible closed input $Y$, write $d(Y)=\dim Y$. Write $a(Y)$ for its generic Hodge orbit dimension, $m(Y)$ for its connected monodromy orbit dimension, and $p(Y)$ for its period dimension. Both orbit dimensions measure motion of the Hodge filtration. Then
$$
p(Y)\le m(Y)\le a(Y),\qquad
c(Y)=a(Y)-m(Y),\qquad
\delta(Y)=a(Y)-p(Y).
$$
The stationary contribution $c(Y)$ can increase on restriction. A member of $Y$ is optimal for a defect if every strict enlargement in $Y$ has larger defect. The source defect is $a-d$ and the period defect is $\delta$. At points both equal $a(x)$.

## When the periods fill the moving orbit

If $p(B)=m(B)$, [the entire atypical family is empty](../ZilberPink/MovingPeriods/Regularity.lean) at a connected neat integral level containing the monodromy, provided the period map is proper. There is no finite-index requirement. The conclusion allows $a(B)>m(B)$ and critical points of the map.

Monotonicity gives $\delta(Y)\ge c(Y)\ge c(B)=\delta(B)$, ruling out numerical atypicality. The other test involves singularities of the period image. Over each value, [all local lifts](../ZilberPink/MovingPeriods/Charts.lean) obey a common analytic graph with at most $m(B)$ parameters. Properness supplies compact lifts, and dense maximal period rank gives a regular image germ. The proof uses torsion-freeness and preservation of the moving directions at the chosen level. It does not assert smoothness at arbitrary levels.

See [Baldi, Klingler and Ullmo, Definition 2.2 and Remark 2.3](https://www2.mathematik.hu-berlin.de/~klingleb/papiers/BKUv4.pdf#page=4) for both tests, and [Lemma 5.6 and Remark 5.8](https://www2.mathematik.hu-berlin.de/~klingleb/papiers/BKUv4.pdf#page=19) for the comparison with monodromy.

## One fiber comparison and conjugation

Take systems $U,T$ of the same weight, on smooth bases $A,B$. Suppose $p_T(B)=a_T(B)$. It suffices to find fibers $U_x,T_y$ such that
$$
a_U(x)=a_U(A),\qquad a(U_x\oplus T_y)=a_T(y).
$$
The target fiber can have smaller orbit dimension than that of $T$ on $B$. After fixing finitely many complex coefficients, every field automorphism acting on $A$ preserves $a_U$ on **all** subvarieties. The same holds for sums of such systems with arbitrary summands of period dimension zero.

The [comparison at a maximal-rank fiber](../ZilberPink/GenericFiberComparison.lean) supplies one-sided comparisons elsewhere. Holding each source fiber fixed, [a special enlargement in the target](../ZilberPink/MovingPeriods/Comparison.lean) gives a replacement fiber for which both ranks and the joint rank agree. It can be chosen in any prescribed nonempty Zariski open. Countability then gives [a dominant algebraic correspondence](../ZilberPink/MovingPeriods/Correspondence.lean). Noetherian induction needs only finitely many such correspondences to cover the source. Fix their coefficients and apply the [conjugation theorem for filling systems](../ZilberPink/ModelConjugation/Filling.lean).

This dimension comparison supplies no absoluteness assertion about an individual Hodge tensor or its integral denominator. Compare [Orr, Corollary 5.3](https://arxiv.org/pdf/1812.06819#page=11) on conjugates of special subvarieties in Shimura varieties, and [Klingler, Otwinowska and Urbanik, Proposition 3.1](https://www2.mathematik.hu-berlin.de/~klingleb/papiers/FieldsDefinitionHodgeLocusRevision.pdf#page=8) on monodromy after twisting the local system.

## When the moving part admits an elliptic comparison

The [comparison hypothesis](../ZilberPink/MatchGenerated.lean) uses the moving adjoint. At each point, adjoining the moving adjoint fiber to the endomorphism structures of finitely many elliptic fibers must leave their joint Hodge orbit dimension unchanged. The parameters and the initial number of fibers may vary. A [single Legendre power](../ZilberPink/MovingPeriods/Elliptic.lean) then suffices. Applying modular Mordell–Lang with finitely many prescribed isogeny classes gives
$$
\{x\in Y:a(x)\le c(Y)\}\text{ is Zariski dense in }Y
\quad\Longleftrightarrow\quad p(Y)=m(Y).
$$
For the modular result see [Habegger and Pila, Theorem 3](https://people.maths.ox.ac.uk/pila/BeyondAO.pdf#page=4) for algebraic prescribed values, and [Pila, Theorems 6.2 and 6.6](https://people.maths.ox.ac.uk/pila/EMS.pdf#page=24) for complex ones. Lean uses the project's [modular Mordell–Lang proof](../ZilberPink/ModularOrbits/Theorem.lean).

The [density criterion](../ZilberPink/MovingPeriods/Density.lean) controls strict drops of the function $\min\{\delta,c+1\}$. It gives the following conclusions.

- On every $Y$, only finitely many source-optimal points have rank $c(Y)$.
- If $m(Y)\le p(Y)+1$, there are finitely many period-optimal members. If also $p(Y)\le 2$, source-optimal members are finite in number.
- If $m(B)=p(B)+1$, the maximal numerically atypical members are finite in number. [The full proper-map conclusion](../ZilberPink/MovingPeriods/Locus.lean) at a connected neat integral level holds if each irreducible component $Y$ of the preimage of singular period values satisfies at least one of $\delta(Y)\le\delta(B)$, $p(Y)=0$, or $m(Y)\le p(Y)+1$ with $p(Y)\le2$.
- The [remaining denominator estimate](../ZilberPink/MovingPeriods/Degree.lean) need only cover $0<d(Y)=p(Y)$, $m(Y)\ge d(Y)+2$ and optimal points with $c(Y)<a(x)<a(Y)-d(Y)$.

The hypothesis holds when monodromy is generated by unipotents and each rationally simple ideal has filtered orbit dimension at most one. [The rank bound](../ZilberPink/MovingPeriods/Ideals.lean) passes to regular pullbacks. On [a punctured complex affine line](../ZilberPink/MovingPeriods/Lines.lean), neatness supplies unipotent generators. With the filtered orbit dimension bound of one on each rationally simple ideal, the line argument gives finiteness of **all** source optima, with no bound on $m-p$. These statements use the project's earlier results for split ternary factors.

## Very general curves and fixed summands

Fix a variation $W$ of one weight on a smooth irreducible base $B$ of dimension $d\ge 1$. In the given projective coordinates, cut $B$ by $d-1$ linear forms or $d-1$ quadratic forms. The [section theorems](../ZilberPink/GeneralSections/Finiteness.lean) apply in the following cases.

| Equations | Sufficient hypothesis on $W$ |
| --- | --- |
| Linear | Rationally simple algebraic monodromy and $p_W(B)\ge 3$ |
| Quadratic | Rationally simple algebraic monodromy and $p_W(B)\ge 2$ |
| Quadratic | $p_W(B)=m_W(B)$ |
| Quadratic | Only finitely many irreducible divisors $D$ satisfy $m_W(D)\le m_W(B)-2$ |

For **very general complex coefficients** the section is nonempty, closed in $B$, and each irreducible component is a curve. On every component $C$, the source-optimal subvarieties of $W\oplus A$ are finite for **every** variation $A$ of the same weight and period dimension zero on $B$. One chooses the coefficients before $A$. The finite sets can depend on $A$.

Here [very general](../ZilberPink/GeneralSections/Dimension.lean) means outside the zeros of countably many nonzero polynomials in the coefficient rows. Quadratic rows use all ordered products of two coordinates. Such choices exist even with countably many further polynomial exclusions. There is no guarantee of algebraic coefficients, smoothness or irreducibility. In particular the theorem does not settle a prescribed curve over a number field.

[**FiniteSection.pullback**](../ZilberPink/GeneralSections/Pullback.lean) gives source-optimal finiteness on every closed input after a regular pullback whose image lies in the section. The source can have higher dimension. **FiniteSection.with_fixed** allows a stationary summand on the source itself. For a variation whose moving adjoint is represented by the pullback, **FiniteSection.maximal_atypical** gives finiteness of the maximal atypical members, including the singularity condition. This last statement requires a proper period map and a [domain level](../ZilberPink/IntegralPresentation.lean) containing monodromy.

### Why the section can be chosen first

1. On the square of $B$ take the sum of the two pullbacks of $W$. On the cube take all three. Every tuple lies in a special subvariety of the same Hodge orbit dimension as the tuple. There are only countably many special subvarieties to consider. For Hodge-locus algebraicity see [Cattani, Deligne and Kaplan, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/alg-geom/9402009#page=2).
2. Linear forms interpolate at two distinct points. Quadrics interpolate at three distinct points, even on a line. A [nonzero minor](../ZilberPink/GeneralSections/Interpolation.lean) lets one solve for two or three coefficients in each row. The [dimension count](../ZilberPink/GeneralSections/Incidence.lean) excludes every special locus of dimension less than $2(d-1)$ or $3(d-1)$, respectively, for tuples of distinct points. An additional polynomial ensures the cut has pure dimension one and meets any specified nonempty open on each component.
3. Freeze $W_u$ at $u\in C$. The test is whether the Hodge orbit dimension of $W_u\oplus W_x$ is at least two below the generic dimension for $W_u\oplus W$ on $C$. In the [quadratic case](../ZilberPink/GeneralSections/Triples.lean), two distinct such points away from $u$ give a joint rank locus of dimension at least $3d-3$. For a component of the fiber over $u$ through the triple, at least one of the two projection closures has dimension at least $d-1$. It lies in a divisor with moving orbit loss at least two. Such divisors that do not contain $C$ contribute one finite set independent of $u$. Away from that set and $u$ there can be **at most one** further point. The [linear case](../ZilberPink/GeneralSections/Pairs.lean) leaves none outside the anchor and its own finite exceptional set. That set also accounts for points outside the open of generic period fiber dimension and the drops associated with those anchors. For the related positive-period theory see [Baldi and Urbanik, Theorem 1.10 and Corollary 1.12](https://arxiv.org/pdf/2406.16628#page=7).
4. The library's [finite choice of fibers](../ZilberPink/FrozenOneOptima.lean) reduces the conclusion for an added stationary summand to finitely many anchors in $C$. For each fixed anchor, even one outside $C$, both arithmetic estimates below follow from finiteness. This gives no effective or anchor-independent bound on denominators.

## Sections of arbitrary dimension

Write $n=\dim B$, choose $0\le d\le n$ and cut by $m=n-d$ equations. The [higher-dimensional results](../ZilberPink/GeneralSections/Higher.lean) give a nonempty closed section of pure dimension $d$ for very general complex rows. There are two separate hypotheses.

### Moving dimension and codimension

Assume that for each irreducible closed $Y\subseteq B$ of codimension at most $d$,
$$
m_W(B)-m_W(Y)\le n-\dim Y.
$$
For instance, this holds if $m_W(B)=n$ and $p_W(Y)=\dim Y$ on all closed irreducible inputs.

- **System fixed in advance.** For linear sections, every component $C$ has $a_W(C)=a_W(B)$. No subvariety of $C$ has smaller source defect than $C$. This also works for sections pulled back along a regular embedding with a regular left inverse. If $p_W(B)=n$, then $p_W(C)=d$ and the numerical atypical family is empty on every regular pullback with image closure $C$.
- **Stationary summand chosen later.** Use forms of degree $d+1$, with coefficients indexed by ordered products of coordinates. For every stationary $A$ of the same weight on $B$, only finitely many members of $C$ have strictly smaller source defect for $W\oplus A$ than $C$ does. They are all points. In particular the optima **relative to $C$** are finite. For the sum with a single frozen fiber from $u\in C$, there are at most $d+1$ such points, including $u$ if it qualifies. The bound for a general $A$ can depend on $A$.

The second result alone gives no finiteness inside arbitrary smaller inputs. If $p_W(C)=d$, **ManySection.numerical** applies to every regular pullback of the sum with image closure $C$. The numerically atypical family has finitely many maximal members and its union is Zariski closed. This period dimension holds on the chosen sections when $p_W(B)=n$. A numerical drop upstairs forces a source-defect drop on the image closure. Maximal members lie among the finitely many components of the preimages of the exceptional points.

For the same pullbacks with image closure $C$ and $p_W(C)=d$, **ManySection.bku** includes the singularity test under the domain-level and properness hypotheses. Each component of the preimage of singular period values must have period dimension zero or have period defect at most that of the whole pullback base. This condition is vacuous for a regular period image.

### Finiteness on every closed input

Suppose instead that only finitely many irreducible closed $Y\subseteq B$ of codimension at most $d$ satisfy $m_W(Y)\le m_W(B)-2$. Then **high_degree_of_finite_loss** gives [finiteness inside every closed input](../ZilberPink/GeneralSections/Pullback.lean) in each component of a section cut out by $n-d$ very general forms of degree $d+1$. It holds for $W\oplus A$ with any same-weight stationary summand $A$ chosen afterward. Each exceptional $Y$ has dimension $m$. Otherwise slicing its smooth open through a very general point would produce further exceptional members. The section meets their union in finitely many points.

For this hypothesis the pullback need only have image contained in a component. **FiniteOn.maximal_atypical** covers variations whose moving adjoint is represented by that pullback, with the domain-level and properness hypotheses. It needs no additional condition on the singular period values.

### Dimension of tuple intersections

[Products of $d+1$ linear forms](../ZilberPink/GeneralSections/Powers.lean) interpolate at $d+2$ distinct points. A countable choice of [auxiliary linear sections](../ZilberPink/GeneralSections/Dimension.lean) reduces testing dimension to testing avoidance after complementary cuts. Thus in any special locus of the sum of the $d+2$ pullbacks of $W$, imposing membership of every coordinate in the section costs at least $(d+2)m$ dimensions away from the diagonals.

For $u\in C$ and $Y\subseteq C$ positive-dimensional, use this estimate on $\{u\}\times Y^{d+1}$. The [fiber and projection argument](../ZilberPink/GeneralSections/Tuples.lean) enlarges $Y$ in $B$ to dimension at least $m+\dim Y$ without changing its Hodge orbit dimension for $W_u\oplus W$. For points, apply the estimate to $u$ and $d+1$ distinct candidates, all different from $u$. At least one candidate admits an enlargement of dimension at least $m$. These two arguments explain the different bounds and why the section can be chosen before $A$.

### Isogeny classes on a Legendre power

Let $B$ be a product of $k=m+d$ Legendre lines, with $d>0$. Each coordinate parametrizes an elliptic curve. The sum of the $k$ standard systems has $p(Y)=\dim Y$ on every irreducible input and $m_W(B)=k$.

Cut by $m$ very general forms of degree $d+1$ in the Segre coordinates of this product. **After** choosing the section, prescribe any finite list of complex Legendre parameters. Then on each component, [only finitely many points](../ZilberPink/GeneralSections/Legendre.lean) contribute fewer than $m$ distinct new isogeny classes of elliptic curves without complex multiplication. Count classes represented by the coordinates of the point and absent from the list. Lean uses [rational fractional linear changes of period](MODULAR-ORBITS.md) to identify such classes. The same section works for every list, even one depending on the coefficients. For $m>0$ there is no uniform bound over all lists. Include the coordinates of as many points of the component as desired and each of those points adds zero classes.

An explicit sufficient condition for this class count and purity is **joint algebraic independence over $\mathbb Q$ of all entries of all ordered coefficient rows**, before collecting equal monomials. The proof chooses a very general tuple also avoiding all rational polynomial relations. A field automorphism carries that tuple to the prescribed one. It carries the equations and components with it and preserves the isogeny and CM tests. The arbitrary reference list can be transported back first. This argument applies to the class count. It gives no such criterion for arbitrary stationary systems or for prescribed algebraic rows.

For example, on a very general quadratic curve section in three factors, $d=1$ and $m=2$. All but finitely many points contribute at least two new classes for a given list. See also the [prior results for prescribed curves and their different hypotheses](DENOMINATORS.md#prior-results-and-limits-of-the-proof).

## An equivalent test on whole smooth bases

The [equivalence](../ZilberPink/MovingPeriods/Criterion.lean) is an alternative to the [affine principal open criterion](../ZilberPink/ModelConjugation/Criterion.lean). It allows arbitrary complex smooth bases, but eliminates the separate closed input.

Start with a weight-zero system $W$ as in [the moving test](../ZilberPink/ArithmeticSamplesMoving.lean). The monodromy and generic Hodge Lie algebras agree. Their dimension equals the rank of $W$ and is at least four. No nonzero vector is annihilated by the monodromy Lie algebra. Every irreducible closed $Y\subseteq B$ satisfies $p_W(Y)=d(Y)$, and $0<d(B)<a_W(B)$. Choose a point $u$ and put $V=W_u\oplus W$ on $B$, holding the first summand fixed. Only test $u$ if it is itself source-optimal for $V$ in $B$. Then
$$
c_V(B)=a_W(u),\qquad a_V(B)-d(B)=a_W(u)+a_W(B)-d(B).
$$

1. **Denominator.** Over each finitely generated field in $\mathbb C$, bound the Lie projector denominator of $V$ at an optimal point by a polynomial in the joint degree of its chart coordinates, whenever that degree is finite. For elliptic comparisons of the moving part of $V$, test only ranks strictly between the two displayed endpoints.
2. **Conjugation.** For the other systems, transport the strict drop $a_V(x)<a_V(B)-d(B)$ after fixing finitely many complex coefficients. This is required only if $V$ has a rationally simple monodromy ideal of filtered orbit dimension at least two, its orbit ranks are outside the proved class of regular factors, and $W$ lacks the single-fiber comparison above.

In the second test one can restrict the starting points further. Both $u$ and $x$ must be optimal for both $W_u\oplus W$ and $W_x\oplus W$, with $a_W(x)=a_W(u)$. Transport already holds if an irreducible $Z\subseteq B^2$ through $(u,x)$ has
$$
m_1(Z)+m_2(Z)-m_{1\oplus 2}(Z)>d(B),
$$
where the two systems are the pullbacks of $W$ by the projections. This version of the denominator estimate still covers conjugates outside these starting conditions. See [prescribed anchors](#prescribed-anchors) for smaller tests.

The [reduction](../ZilberPink/MovingPeriods/Sections.lean) uses induction on dimension, smooth open pieces, and a finite partition of optimal points by individual rank and an ideal of the stationary part. One anchor per part suffices. Outside finitely many proper exceptional members, strict drops at conjugates give optimal points again. [Counting their orbits](../ZilberPink/GlobalCounts/Criterion.lean) finishes the implication. In the converse direction the conjecture gives finiteness, so a constant denominator bound suffices.

See [Habegger and Pila, Theorem 1.2](https://arxiv.org/pdf/1409.0771#page=3) for the orbit-counting strategy and [Klingler and Tayou, Theorem 1.12](https://arxiv.org/pdf/2504.00865#page=4) for reduction to algebraic parameters in the geometric setting. The Lean tests allow transcendental coefficients and anchors. They do not prove either universal arithmetic input or verify the manuscript's trace comparison and filtered descent.

## Which frozen pairs still need arithmetic comparison?

Write $D_V(Z)$ for the least denominator of the polarized projector onto the generic Mumford–Tate Lie algebra of $V$ on $Z$. Weak optima minimize the defect $m(Z)-\dim Z$ strictly against every larger member of the input, where $m$ is the restricted monodromy orbit dimension. The **restricted monodromy** projector is a different operator. [One nonzero integer clears all restricted monodromy projectors](../ZilberPink/MovingPeriods/WeakOptima.lean) on weak optima in a fixed closed input, including every dense smooth parametrization and choice of marking. On a point the restricted monodromy Lie algebra is zero. This uniform bound alone says nothing about $D_V(\{x\})$.

For two systems of the same weight and one fixed closed input, [`linear_bound`](../ZilberPink/MovingPeriods/Projectors.lean) gives

$$
D_{V\oplus W}(Z)\le C D_W(Z)
$$

on joint weak optima where the first system has full restricted monodromy Lie algebra. The comparison uses the polarization and the splitting by the joint monodromy ideal. It does not assume the two systems are independent.

### Very general anchors

Fix an irreducible anchor space $S$ on which the restricted Lie algebra is full and an irreducible input $T$ for the second variable. For $u\in S$ write $W_u$ for the constant variation with fiber $W(u)$. [`dominant_bound`](../ZilberPink/MovingPeriods/VeryGeneral.lean) gives

$$
D_{W_u\oplus W}(\{x\})\le C D_W(\{x\})
$$

if $x$ is optimal in $T$ for the frozen pair and $(u,x)$ lies on a subvariety of $S\times T$ dominating $S$ whose generic joint Hodge orbit has the same dimension as at $(u,x)$. One $C$ works for all such $u,x$.

The witness exists for every such optimum outside a countable union of proper closed anchor subvarieties. Lean proves that the complement is nonempty. When $T=S$, each such anchor has only finitely many optimal partners of the same individual orbit dimension. Taking $S$ to be the whole base, with full rationally simple monodromy, `simple_degree` transfers a degree estimate for $W$ on $T$ to very general frozen pairs without increasing its exponent.

**The exceptional set may contain every algebraic anchor.** The reduction above calls for *prescribed* anchors, including exceptional ones.

### Prescribed anchors

Suppose monodromy is full and rationally simple. At an anchor of maximal orbit dimension, a [lower-rank frozen optimum](../ZilberPink/MovingPeriods/Frozen.lean) is already optimal without the frozen summand. Its denominator lies between $D_W(\{x\})$ and $D_W(\{u\})D_W(\{x\})$.

On a base of positive dimension $n$, consider the residual reciprocal pairs without shared motion in the [whole-base test](../ZilberPink/MovingPeriods/Criterion.lean). Suppose either individual orbit dimension is maximal. [The rank calculation](../ZilberPink/MovingPeriods/Horizontal.lean) then gives equality of both individual dimensions and the joint orbit dimension with the generic dimension on the base. This calculation only requires that the joint dimension be strictly below the sum, even without optimality. For the residual pairs, the singleton pair is maximal proper special on the square. The horizontal tangent spaces to the Hodge orbits at **both** points have dimension at least $2n$. In particular this case is excluded when the generic orbit dimension is less than $2n$. For the positive-period covering strategy see [Baldi, Klingler and Ullmo](https://arxiv.org/abs/2107.08838).

For a maximal-rank anchor on no positive-dimensional subvariety of period dimension zero, [`simple_anchor_conjugate`](../ZilberPink/MovingPeriods/Frozen.lean) transfers conjugate strict drop on the base from $W$ to the frozen pair if the anchor's horizontal dimension is less than $2n$. There is a uniform denominator bound for equal-rank points optimal for the frozen pair on $B$ when the anchor’s horizontal dimension is also strictly below the ambient orbit dimension. The unrestricted estimate is open. Relations between two fibers can lower their joint orbit dimension without lowering either individual dimension.

Let $W$ have full, rationally simple monodromy Lie algebra on a positive-dimensional base $B$. Write $a=a_W(B)$, $p=p_W(B)$ and $h(x)$ for the horizontal dimension at $x$. Suppose $a_W(u)=a$ and $u$ is optimal for $W\oplus W_u$ on $B$. If $h(u)<a$ or $2p\le a$, [`simple_anchor_degree_iff`](../ZilberPink/MovingPeriods/AnchorDegree.lean) reduces the degree estimate for this frozen sum to the degree estimate for $W$ and a partner estimate restricted to `BKU.transportPoints`.

### Finiteness with a stationary summand

Let $V$ have rationally simple connected monodromy Lie algebra. Use $W$ for its moving adjoint and keep the notation $a,h$ above. On any irreducible closed complex input $Y$ there are [only finitely many](../ZilberPink/MovingPeriods/HorizontalAnchors.lean) source-optimal points for $V$ with

$$
a_W(x)=a, \qquad h(x)<\min(a,2\dim Y).
$$

If the base is stable over $\overline{\mathbb Q}$ and $Y$ is defined there, [the bound $h(x)<2\dim Y$ alone suffices](../ZilberPink/MovingPeriods/ArithmeticAnchors.lean) at transcendental points of maximal moving orbit dimension. The [partner argument](../ZilberPink/MovingPeriods/PartnerBound.lean) uses the smallest subvariety defined over $\overline{\mathbb Q}$ containing the point and can reverse the roles of the two projections.

On any power of the Legendre line $\mathbb C\setminus\{0,1\}$, take the sum of the coordinate variations and any weight-one variation of period dimension zero. For each irreducible closed $Y$ defined over $\overline{\mathbb Q}$, [only finitely many source-optimal points in $Y$ have at most one algebraic coordinate](../ZilberPink/MovingPeriods/OmittedFactors.lean). This conclusion allows a fixed summand with transcendental Hodge data. It gives no finiteness assertion for the complementary set of points.
