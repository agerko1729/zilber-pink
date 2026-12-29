# Geometry of optimal subvarieties

[Formal target and open estimate](../THEOREM.md) · [Types and axioms](../CheckBKU.lean)

The general conjecture requires finiteness, including in period dimension zero. The finite lists of tests and of families below reduce the problem. A single family can have infinitely many fiber values.

Let $V$ be a polarizable integral variation of pure Hodge structure on a smooth irreducible complex quasi-projective base $B$. On an irreducible closed $W\subseteq B$, write $a(W)$ for the dimension of the orbit of the filtration under the generic Mumford–Tate group, $m(W)$ for the corresponding orbit dimension of algebraic monodromy on a dense smooth piece, and $p(W)$ for the period dimension. Thus $p\le m\le a$. All dimensions here are complex. The defects used below are

| Defect | Formula |
|---|---|
| Source | $e(W)=a(W)-\dim W$ |
| Period | $\delta(W)=a(W)-p(W)$ |
| Weak | $m(W)-\dim W$ |

[Baldi, Klingler and Ullmo, Definition 5.5](https://arxiv.org/pdf/2107.08838#page=18) use $m(W)-p(W)$ for weak optimality. Here the signed weak defect uses $\dim W$.

For a fixed closed input $Y$, an irreducible closed $W\subseteq Y$ is optimal for a given defect if every strictly larger member in $Y$ has strictly greater defect. The difference $a-m$ is antitone under inclusion, even for singular members. Hence source optimality implies weak optimality.

## When the periods move

For rationally simple monodromy, the [positive-period theorems](../ZilberPink/Geometric/Positive.lean) give the following conclusions.

- The union of the BKU atypical members with $p(W)>0$ is **not Zariski dense** in $B$. This includes the singular-image clause and assumes a proper period map at a domain level containing monodromy.
- For each irreducible input $Y$, finitely many proper special subvarieties of $B$ cover all $W\subseteq Y$ with $p(W)>0$ and either $e(W)<e(Y)$ or $\delta(W)<\delta(Y)$. The covering subvarieties can extend outside $Y$ and need not be atypical.
- At [monodromy level above two](LEVELS.md), the union of **all** proper special subvarieties with $p(W)>0$ is a proper closed finite union of its maximal members. This and the covering theorem require no proper period map.

The simplicity test excludes nonzero proper rational Lie ideals of monodromy. Stationary factors are allowed. For products, a detection test requires positive period dimension for **each** system on a finite list. At a member with $a(W)=a(B)$ the test must imply $m(W)=m(B)$. At neat monodromy level, Lean constructs such a list of weight-zero moving systems. The same three conclusions hold with the list test replacing $p(W)>0$. The high-level hypothesis concerns every simple moving ideal. Positive dimension of $W$ alone does not imply movement.

## A finite list of period maps

Assume neat monodromy, and fix an irreducible $Y$. In [Families.lean](../ZilberPink/Geometric/Families.lean), `finite_ranked_families` supplies finitely many triples. Each consists of an irreducible $D\subseteq Y$, a dense smooth open piece of $D$, and an auxiliary weight-zero variation $U$ there, locally represented by $V$. For each weak optimum $W$ some triple has the following properties.

1. $W$ restricts to a nonempty irreducible closed member $T$ on the piece. The closure of its image in $B$ is $W$.
2. $T$ is a maximal irreducible **algebraic** member inside a fiber of the period map of $U$. Its dimension is $\dim D$ minus the period dimension of $U$ on the piece.
3. Every strictly larger irreducible closed member on the piece has positive $U$-period dimension.
4. For this choice of triple, $m_V(D)-m_V(W)$ equals the monodromy orbit dimension $m_U$ on the piece.

This allows $W$ to be a point. It gives neither a bound on the number of fibers used nor an algorithm for constructing their values.

## Period dimension zero

For a weight-zero system $R$ on a smooth irreducible base $S$, let $E_R$ be the following union.

1. Take the maximal elements **among all** $R$-special subvarieties $W$ with $\delta_R(W)<\delta_R(S)$.
2. Keep those satisfying $p_R(W)=0$ and $\dim W=\dim S-p_R(S)$. Take their union.

The members in step 2 have the generic fiber dimension and can be positive-dimensional. The universal non-density assertion for $E_R$ is **unproved** in this library.

[PeriodZero.lean](../ZilberPink/Geometric/PeriodZero.lean) gives three ways to use this test.

- **One base.** Assume neat monodromy for $V$, a domain level containing the monodromy and a proper period map at that level. There are finitely many weight-zero local Hodge representations $R$ of $V$ on $B$ and one nonempty Zariski open $O$ on which the BKU atypical locus equals $\bigcup_R E_R$. The open avoids the preimage of the singular locus of the period image. This equality of point sets detects global non-density. It gives no classification of subvarieties atypical solely through singularity.
- **Every input for one variation.** Assume only neat monodromy. For each irreducible $Y\subseteq B$ choose any smooth open piece $P_Y\to Y$. Lean supplies a finite list of represented systems **per piece**. The images of their $E_R$ lie in the union of the strict source-defect drops in $Y$ and cover it off a proper closed subset. By Noetherian induction, finiteness of source optima in every closed input is equivalent to non-density of these images in every $Y$. If the base is stable over $\overline{\mathbb Q}$ and **all** special subvarieties of $V$ descend to that field, it suffices to use $\overline{\mathbb Q}$-defined inputs and algebraic points **of the images in $B$**. No arithmetic structure on $P_Y$ or algebraicity of a lift is assumed.
- **The conjecture.** `BKU.conjecture_iff_expected_zero` quantifies over every smooth base and every weight-zero variation, with no properness or level hypothesis on the tests. It identifies non-density of each $E_R$ with the [full formal conjecture](../ZilberPink/BKUStatement.lean). To recover the singular-image clause, use optimal finiteness separately in the base and in the closed preimage of the singular locus. An earlier [embedded maximal-point criterion](../ZilberPink/MaximalPointZilberPink.lean) already gives a universal reduction to period zero.

For the first two statements, the fixed part of the adjoint variation matters. After reduction to weight zero, take a weak optimum $W$ meeting the common open. Retain the moving factors contracted on $W$ together with the stationary part. For the resulting $R$,
$$
a_V(T)=a_R(T)+m_V(W) \qquad (W\subseteq T\subseteq S).
$$
Every orbit-dimension increment above $W$ is preserved. A maximal strict source drop thus transfers to a maximal numerical member for $R$. The stationary part has constant periods but can contribute to orbit dimension. No independent frozen fiber is needed.

## When the families yield finiteness

At neat monodromy level, [the centralizer test](../ZilberPink/Geometric/Centralizer.lean) gives finiteness of the weak optima passing the test on any fixed closed input. On a chosen dense smooth open of $W$, at **every** point $x$, require that the image of
$$
\mathfrak m_{B,x}\cap Z_{\mathrm{End}(V_x)}(\mathfrak m_{W,x})
\quad \text{in}\quad \mathrm{End}(V_x)/F^0\mathrm{End}(V_x)
$$
have complex dimension at most one. The two Lie algebras come from algebraic monodromy on the base and on the piece. The quotient removes endomorphisms preserving the Hodge filtration. At a singleton the restricted monodromy is zero, so the test fails whenever the ambient monodromy orbit dimension is at least two.

For the chosen triple above, the represented orbit dimension $m_U$ is bounded by this commuting rank. This follows by splitting off the ideal acting trivially on $U$ in the joint monodromy Lie algebra. If $W\subsetneq D$, weak optimality would give $m_U>\dim D-\dim W\ge1$. Hence $W=D$ for one of the finitely many triples. Passage to the endomorphism variation preserves the commuting rank and handles arbitrary weight.

Assume again that monodromy is neat. If the model is stable over $\overline{\mathbb Q}$ and all special subvarieties are defined over that field, the same test on the **arithmetic envelope** of each member also yields finiteness for source optima. The envelope is the smallest subvariety defined over $\overline{\mathbb Q}$ containing the member. The [spreading argument](../ZilberPink/Geometric/Spread.lean) lifts each optimum to an optimum on a common total space. Its image closure is the envelope. The original optimum is a component of the intersection of its envelope with the fixed input. This uses arithmeticity of special subvarieties as a hypothesis. It does not prove the arithmetic comparisons of the manuscript.

### Centralizers and relative orbit dimensions

Write $c(W)$ for the commuting rank above and $s(W)=a(W)-m(W)$. [One point suffices](../ZilberPink/Geometric/CentralizerGaps.lean#L229) to compute $c(W)$ on any smooth model whose regular map to $B$ has image closure $W$.

Fix a closed input $Y$. Intersect the ambient generic Lie algebra with the Lie normalizer of restricted monodromy. In arbitrary weight, without neatness or simplicity, [`centralizer_cert_on_weak`](../ZilberPink/Geometric/CentralizerGaps.lean#L86) bounds the denominator of the projector onto **this intersection** uniformly over all weak optima $W$ in $Y$, smooth presentations and marks. The rank of the intersection modulo $F^0$ is at most
$$
m(W)+c(W)+s(B).
$$
[Finitely many weak optima](../ZilberPink/Geometric/CentralizerGaps.lean#L272) have this bound strictly below $a(T)$ for every $W\subsetneq T\subseteq Y$. This includes all weak optima with $c(W)\le1$ and all source optima with $c(W)\le s(W)-s(B)+1$.

Among [maximal numerically atypical special members](../ZilberPink/Geometric/CentralizerGaps.lean#L297) of $B$, finiteness holds for
$$
c(W)\le m(B)-m(W)-[p(B)-p(W)].
$$
If $p(W)=0<p(B)$, then $m(W)=0$ and $c(W)=m(B)$, so [this test fails](../ZilberPink/Geometric/CentralizerGaps.lean#L356). At a domain level containing monodromy with a proper period map, the [BKU version](../ZilberPink/Geometric/CentralizerGaps.lean#L331) proves finiteness of maximal atypical members, including those atypical solely by singularity, under the bound $c(W)\le s(W)-s(B)+\max(1,\delta(B)-\delta(W))$.

For a local Hodge representation $V$ of $J$, put $i=a_J-a_V$. Suppose certificates for $V$ lift to $J$ at marks $x\in A$, with a new denominator bound depending only on the initial bound and an extra rank allowance of $i(\{x\})$. [One finite list](../ZilberPink/Geometric/RelativeRank.lean#L35) in $Y$ then suffices for all $W\subseteq Y$ where some $x\in W\cap A$ has Mumford–Tate group for $J$ of the generic dimension on $W$. Each lies in a listed $T$ with $i(T)=i(W)$. Hence only finitely many such $W$ are optimal for $i$ in $Y$. For irreducible $Y$, take the maximal members with $e_J(W)<e_J(Y)$. [Finitely many](../ZilberPink/Geometric/RelativeRank.lean#L99) have such a mark and satisfy $i(Y)-i(W)\ge\dim Y-\dim W$.

For $J=U\oplus V$, [finiteness](../ZilberPink/Geometric/RelativeRank.lean#L144) holds among maximal numerical members with
$$
p_J(B)-p_J(W)\le i(B)-i(W)
$$
if $U$ has full monodromy on $W$ (equality of monodromy and generic Lie algebras). In positive rank, fullness forces weight zero since nonzero weight gives scalar dilations and monodromy preserves the polarization. Source optima with this fullness condition are finite in $Y$ if $V$ has finite source optima in every closed input. In weight zero, [`CoveredPair`](../ZilberPink/Isolation/UncoveredPairs.lean#L85) gives [another lifting criterion](../ZilberPink/Geometric/RelativeRank.lean#L172) when $U$ has full, rationally simple monodromy on $B$. One such mark of generic group dimension suffices for the same numerical test.

Under these weight-zero ambient hypotheses, take an irreducible curve $Y$ with $i(Y)>0$ and $a_U(B)>1$. Write $L,R$ for the pullbacks of $U,V$ along the two projections. [`finite_curve_intersections`](../ZilberPink/Isolation/CoveredDrops.lean#L137) proves that the union of the diagonal intersections is finite over **all** irreducible $Z\subseteq Y^2$ satisfying
$$
p_L(Z)>0,\qquad a_L(Z)=a_U(B),\qquad a_{L\oplus R}(Z)<a_L(Z)+a_R(Z).
$$
Both ranks can fall at the intersection. No horizontal gap or degree bound is required.

**Pairs of any common pure weight.** Passing from $U,V$ to $\operatorname{End}(U),\operatorname{End}(V)$ preserves the joint orbit dimension and period dimension on every subvariety. The [three resulting theorems](../ZilberPink/Geometric/RelativeRank.lean) use the same inequalities for the original pair.

- `finite_end_restricted_numerical` tests fullness of $\operatorname{End}(U)$ on the member.
- `finite_end_restricted_optima` uses that same fullness condition and assumes finiteness of source optima for $V$ in every closed input.
- `finite_end_curve_intersections` uses full, rationally simple monodromy for $\operatorname{End}(U)$ on the base and the curve hypotheses above.

**Example of the two numerical tests.** Take the [moving system of the Legendre pair](../ZilberPink/LegendrePair.lean) on $C=\mathbb A^1\setminus\{0,1,2\}$. Its monodromy Lie algebra is full, with orbit dimension two and period dimension one. On $C^2$ take the sum of the two pullbacks. Independent loops give the product Lie algebra on the surface. On the diagonal the two pullbacks coincide, so the restricted monodromy is diagonal and its centralizer in the product Lie algebra is zero. The period defect falls from $4-2$ to $2-1$. The only strict irreducible enlargement is the surface, so the diagonal is special and maximal numerical. Its increment over the second pullback falls from two to zero while the period dimension falls by one. [`Legendre.exists_numerical_diagonal`](../ZilberPink/Geometric/Diagonal.lean) verifies the ranks, maximality and both tests for this positive-period example.

### Finiteness with prescribed images

Let $U,V$ be variations of the same pure weight and arbitrary ranks on the base $B$. Write $m_U(Z)$ for the orbit dimension of restricted connected monodromy. Set
$$
j(Z)=m_U(Z)+m_V(Z)-m_{U\oplus V}(Z).
$$

[Correspondences.lean](../ZilberPink/Geometric/Correspondences.lean) proves three finiteness results with no height cutoff.

- In each irreducible closed $Y$, only finitely many members are maximal for $j(Z)-j(Y)>\dim Y-\dim Z$.
- Suppose the systems are pulled back by regular maps $f$ and $g$. In any closed input, only finitely many weak optima of their sum have given Zariski image closures $\overline{f(Z)}$ and $\overline{g(Z)}$. For a proper period map at a domain level containing the monodromy of the sum, the same conclusion holds among globally maximal BKU atypical members, including those qualifying by singularity.
- On the square of a curve $Y$, use the pullbacks of $U$ and $V$ by the first and second projections. Only finitely many irreducible closed correspondences dominating both copies of $Y$ lose at least two joint monodromy orbit dimensions relative to $Y^2$. Their intersections with the diagonal are finite after discarding those containing it. This allows partial losses, and requires neither fullness nor rational simplicity. The theorem `of_full_simple` checks the inclusion of the correspondences in the earlier curve criterion.

On a smooth piece of $Y$, take the centralizer of the restricted joint monodromy inside the ambient joint monodromy. Its rank modulo the flag stabilizer is at most the sum of the two individual losses. For the Lie normalizer in the generic Lie algebra the corresponding upper bound is $a_{U\oplus V}(Y)-[j(Z)-j(Y)]$, where $a$ denotes Hodge orbit dimension. Thus a weak optimum where $j$ increases admits a bounded Lie certificate of strict orbit drop. Non-density and Noetherian induction give finiteness for members simultaneously optimal for weak defect and for $-j$. With prescribed images, restrict the input to the inverse images of both closures. Neither individual monodromy rank changes under enlargement there.

For an earlier finiteness theorem on smooth curve products using joint **Hodge** orbit loss, see [`Variation.coupledCurves_finite`](CORRESPONDENCES.md#two-smooth-curves). The set of possible image pairs may be infinite. In particular, this argument gives no bound on points with varying images.

## Why density forces a full orbit

The geometric argument rests on [`weak_density`](../ZilberPink/Geometric/Density.lean). Fix an irreducible input $Y$ and an integer $\alpha$. Suppose the members of $Y$ of weak defect below $\alpha$ and positive period dimension for every variation on a given finite list have Zariski-dense union. Then every nonempty relative Zariski open meets a member with these properties and with $a(W)=a(Y)$. This member can be newly constructed.

1. On a smooth open, use a flag differential equation. Irreducibility reduces a dense union to fixed member dimension $d$ and a common upper bound $q$ on restricted monodromy orbit dimension, with $q-d<\alpha$.
2. [Record a space of matrices and a flag](../ZilberPink/Geometric/Incidence.lean). The space contains the grading and has rank at most $q$ modulo the flag stabilizer. Lift immersed germs of the members to this incidence. Nonvanishing derivatives detect period movement.
3. On a dominant component, constructibility gives a nonempty relative open contained in the incidence. Shrink to the locus of maximal differential rank. [The constant-rank theorem](../ZilberPink/Geometric/Fibers.lean) propagates germs to nearby centers. A [classical neighborhood](../ZilberPink/Geometric/Centers.lean) now allows a Baire argument to avoid the countably many proper Hodge loci.
4. The [algebraic bound on flag lines](../ZilberPink/Geometric/FlagLines.lean) and the [period graph inequality](PERIOD-GRAPHS.md) give $d+m(W)\le\dim W+q$ on the projected germ's Zariski closure. Thus the weak defect still lies below $\alpha$. This step requires no analytic choice of auxiliary frames.

When $a(Y)=a(B)$, take $\alpha=m(B)-\dim Y$. Detection gives $m(W)=m(B)$. Then $W\subseteq Y$ rules out $m(W)-\dim W<\alpha$. For the family theorem, [partition the simple moving factors](../ZilberPink/Geometric/Factors.lean) according to which periods are constant. The dimension inequality and weak optimality force the expected fiber dimension on an open set. Noetherian induction covers its complement.

## Relation to prior work

[Baldi, Klingler and Ullmo, Theorems 1.5, 3.1 and 6.1](https://arxiv.org/pdf/2107.08838) give the high-level algebraicity and geometric Zilber–Pink results that motivate these statements. [Baldi and Urbanik, Theorem 1.10](https://arxiv.org/pdf/2406.16628#page=7) treat families of maximal weakly atypical members in a mixed setting, with effective methods. Their [Corollary 1.12](https://arxiv.org/pdf/2406.16628#page=8) gives positive-period non-density under rational simplicity. Compare [Daw and Ren, Proposition 6.3](https://arxiv.org/pdf/1703.08967#page=14) and [Binyamini and Daw, Theorem 3](https://arxiv.org/pdf/2105.12760#page=2) on families of weak optima in Shimura varieties, and [Klingler, Otwinowska and Urbanik, Theorem 1.12](https://arxiv.org/pdf/2010.03359#page=5) on fields of definition under a weakly non-factor hypothesis. The [period graph proof](PERIOD-GRAPHS.md) describes its relation to [Bakker and Tsimerman's Ax–Schanuel theorem](https://arxiv.org/abs/1712.05088).

[Klingler and Tayou](https://arxiv.org/abs/2504.00865) treat certain inputs over complex fields, including a result for absolute mixed variations of geometric origin. [Goel's preprint on smooth projective families](https://hexagonmath.org/2612.05291v2) claims strong Zilber–Pink for their cohomology. It describes its main Lean deductions as conditional on mathematical inputs. [Goel's separate mixed Hodge preprint](https://github.com/david44hello/paper_mixed-hodge-zilber-pink-conjecture/blob/cc69c446f1bc112a987a154cf6053c1bb8fb1c65/paper/mixed_hodge_zilber_pink_conjecture_v2.tex#L617-L644) invokes two inputs from the conditional manuscript in this repository. See the [dependency note](../../REVIEW.md#dependency-reported-after-revision-8). None of these claims is taken as an axiom.

The formal results use explicit rank, movement and centralizer tests for pure variations. No identification with all the group-theoretic conditions in these papers, effective algorithm, or proof of the general period-zero conjecture is claimed.
