# Comparison at one generic fiber

Let $V,W$ be polarizable integral pure variations of the same weight on smooth irreducible quasi-projective models $A,B$. Write $a_V(Y)$ for the generic Mumford–Tate orbit dimension on an irreducible subvariety $Y$, $a(V)=a_V(A)$ and $p(V)$ for the period dimension on $A$. For a Hodge structure $H$, write $a(H)$ for its Mumford–Tate orbit dimension.

Suppose $p(W)=a(W)$. By [`plotMatch_iff_generic`](../ZilberPink/GenericFiberComparison.lean), the following are equivalent.

1. Some $x\in A$ and $y\in B$ satisfy $a(V_x)=a(V)$ and $a(V_x\oplus W_y)=a(W_y)$.
2. For every holomorphic map germ $f:(\mathbb C^d,0)\to A$ there is a holomorphic map germ $g:(\mathbb C^d,0)\to B$ such that $a(V_{f(t)}\oplus W_{g(t)})=a(W_{g(t)})$ near $t=0$.

The second equality in condition 1 tests the **joint** Mumford–Tate group. The point $y$ may be special or critical. The proof lifts the transported flags to the [joint orbit](../ZilberPink/JointHodgeOrbit.lean), then uses [rational translation](../ZilberPink/CMFilling.lean) to lift the second flag germ where the period map is submersive. Even when $f(0)=x$, condition 2 does not prescribe $g(0)=y$.

## Finiteness

Under these conditions, finiteness of the optimal subvarieties in every Zariski closed subset of $B$ transfers to $A$. Write $e(Y)=a_V(Y)-\dim Y$. An irreducible $Y$ is optimal in a closed subset if $e(Y)<e(Z)$ for every strict irreducible enlargement $Z$ within that subset.

An [equivalent formulation](../ZilberPink/PullbackZilberPink.lean) concerns every regular pullback and every admissible arithmetic level containing its monodromy. The atypical locus defined by period germs is a union of finitely many atypical special subvarieties. At levels where the period map is proper, this gives the [Baldi–Klingler–Ullmo conclusion](../THEOREM.md) for the period image. There are finitely many maximal atypical special subvarieties, including those mapping entirely into the singular locus of the period image.

The [elliptic applications](../ZilberPink/GenericFiberApplications.lean) give unconditional cases on complex bases. In weight one it suffices that $a(V)\le 2$ and that a finite family of [rational elliptic quotients](../ZilberPink/EllipticFactorDecomposition.lean) at one fiber with $a(V_x)=a(V)$ detects which elements of its Mumford–Tate Lie algebra preserve the filtration. For arbitrary weight, one may apply the joint orbit test to the endomorphism Hodge structures of such a fiber and of a fiber of a Legendre power with at most two coordinates.

## Arithmetic descent

Suppose also that both models are stable under automorphisms of $\mathbb C$ fixing $\overline{\mathbb Q}$. Let $E(Y)$ be the smallest subvariety defined over $\overline{\mathbb Q}$ containing $Y$, and $m(V)$ the monodromy orbit dimension. [Correspondences dominating $A$](../ZilberPink/CorrespondenceDescent.lean) give

$$0\le a_V(E(Y))-a_V(Y)\le a(V)-m(V).$$

If the upper bound is zero, every special subvariety descends. If it is at most one, every optimal subvariety of a closed subset defined over $\overline{\mathbb Q}$ descends.

The [fixed slice](../ZilberPink/GenericFiberApplications.lean) attains the bound. Restrict the Legendre square to $t\mapsto(t,c)$ for a suitable transcendental $c$. Then $a(V)=2$ and $m(V)=p(V)=1$. The point $c$ is special, has orbit dimension one and has the whole Legendre line as its arithmetic envelope. Numerical atypicality tests for a strict drop in orbit dimension minus **period dimension**. This difference equals one both at $c$ and on the line.

## Limits

[Horizontality](../ZilberPink/OrbitComparisonHorizontal.lean) is necessary throughout the connected real generic orbit of $V$, even outside the period image. At every flag $F$ there, every element $T$ of the complex generic Mumford–Tate Lie algebra satisfies $T(F^p)\subseteq F^{p-1}$ for all $p$. Any nonzero adjoint Hodge component of degree below $-1$ rules out this comparison. High weight alone does not.

[Matching extends to finite sums](../ZilberPink/PeriodModelComparison.lean) using products of comparison systems. To transfer finiteness after adjoining a summand of period dimension zero, finiteness on every pair of comparison systems over the product of their bases suffices. For stable systems of full period dimension the open arithmetic projector estimate would supply this hypothesis. The general conjecture remains unproved in Lean.
