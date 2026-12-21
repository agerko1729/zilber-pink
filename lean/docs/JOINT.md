# How summands affect arithmetic descent

On a smooth stable coordinate model $B$, let $Y$ be any irreducible closed subvariety and let $E(Y)$ be its [arithmetic envelope](ENVELOPES.md). For a polarized integral variation $V$, let $a_V$ and $p_V$ denote Hodge orbit and period dimension. Put

$$
\Delta_V(Y)=a_V(E(Y))-a_V(Y).
$$

For a special $Y$, descent to $\overline{\mathbb Q}$ is [equivalent](../ZilberPink/BKUAnchorSpecials.lean) to $\Delta_V(Y)=0$. [Small Hodge domains](TORI.md) give one unconditional class where every special descends. Below we allow arbitrary domains and describe which summands can obstruct descent. No general finiteness assertion follows without additional estimates.

## The summand bound

Let $m_V(Y)$ be the dimension contributed by algebraic monodromy on a smooth dense piece of $Y$. More precisely, it is the dimension of the image of the monodromy Lie algebra modulo the stabilizer Lie algebra of the Hodge filtration. Lean proves that [every smooth model mapping regularly to $B$ with image dense in $Y$ gives the same number](../ZilberPink/BKUJointRestriction.lean), at any marking. In particular

$$
p_V(Y)\le m_V(Y)\le a_V(Y).
$$

For a second variation $W$ of the same weight, [the two-sided bound](../ZilberPink/BKUJointGain.lean) is

$$
0\le\Delta_{V\oplus W}(Y)-\Delta_V(Y)\le a_W(E(Y))-m_W(Y).
$$

This works on singular $Y$. It assumes no arithmeticity of the filtration or of the flat connection. It allows relations between the two actions.

Here is why the upper bound can subtract the entire monodromy contribution. Work on nested smooth pieces of $Y$ and $E(Y)$, at a common marking. Spreading shows that the larger generic Hodge group normalizes the smaller algebraic monodromy Lie algebra $N$. Each generic Lie algebra splits as $N$ plus its own part commuting with $N$. [Ranks modulo the flag stabilizer add](../ZilberPink/BKUAnchorCentralizerIdentity.lean) in this decomposition. Thus the change comes entirely from the two commuting parts.

The block projections are [onto](../ZilberPink/BKUJointProject.lean) for both the generic Lie algebras and monodromy. They send commuting directions to commuting directions. The sum of the individual commuting ranks bounds the larger joint commuting rank above. The smaller one is [at least](../ZilberPink/BKUJointCentralizer.lean) $a_V(Y)-m_V(Y)$. Subtracting gives the [bound under normal pullback](../ZilberPink/BKUJointNormal.lean). The smaller monodromy Lie algebra in this proof is allowed to project non-injectively onto either summand.

## Which factors can be deleted?

For a finite list $L$ on $B$, let $\Delta_L$ denote the gain for its joint system. Retain the terms $U$ with $r_U(Y)=a_U(E(Y))-m_U(Y)>0$ in a sublist $R$. Then [Lean proves](../ZilberPink/BKUJointList.lean)

$$
\Delta_L(Y)=\Delta_R(Y),\qquad
\Delta_L(Y)\le \Delta_K(Y)+\sum_{U\in L,\ U\notin K} r_U(Y)
$$

for any auxiliary list $K$. The sum uses the multiplicities in $L$. For a special $Y$, [descent is equivalent](../ZilberPink/BKUJointOptima.lean) to equality of orbit dimensions on $Y$ and $E(Y)$ for every pair in $R$. Repeated indices are allowed.

For a source optimum $Y$ on an arithmetic input, the reduced system retains optimality inside $E(Y)$. Indeed, all orbit increments from $Y$ up to any intermediate subvariety are preserved. Failure of descent forces $\Delta_R(Y)>\dim E(Y)-\dim Y\ge1$. Thus an arithmetic auxiliary system can [force descent](../ZilberPink/BKUJointDescent.lean) even if some terms have positive remainder.

Suppose each summand either has $a_U(E(Y))\le1$ or satisfies both of the following on some stable smooth open of $E(Y)$.

- The monodromy Lie algebra has no nonzero proper rational ideal.
- Monodromy contributes the full generic orbit dimension.

Then every member of $R$ has $p_U(Y)=0$. Indeed, [positive period dimension forces the full monodromy contribution](../ZilberPink/BKUJointSimple.lean) in the second case. Hence the [joint system of all terms stationary on $Y$](../ZilberPink/BKUJointStationary.lean) has period dimension zero there, preserves the gain exactly, and preserves optimality inside the envelope. Simplicity is tested on the **envelope**. Loop irreducibility on the original model is not substituted for that hypothesis.

## Adjoining a period-zero system

On a stable smooth model $B$, take two systems $V$ and $C$ of the same weight, with $p_C(B)=0$. Suppose every special subvariety for the external square of $V$ is arithmetic. This holds for the [lists of pullbacks from small domains](../ZilberPink/BKUReturnSpecials.lean). Suppose $V\oplus C$ locally represents $W$. On every irreducible closed subvariety of every $D\times B^n$ with stable parameter model $D$, the joint variation from $W$ has gain at most $c=a_C(B)$. [The proof](../ZilberPink/BKUConstantGainPower.lean) uses one frozen fiber of $C$ to represent **all** constant slots. When $c\le1$, [complex and arithmetic optima for the source defect $a-\dim$ coincide](../ZilberPink/BKUConstantGainBound.lean) on every arithmetic input in those powers.

The bound is [sharp](../ZilberPink/BKUConstantGainSharp.lean). In the [Legendre example](../ZilberPink/BKUConstantGainExample.lean), freeze a fiber of the usual system on the twice-punctured affine line. Both summands have arithmetic specials and generic orbit dimension one. The sum has generic orbit dimension two and period dimension one. At the chosen transcendental point its orbit dimension is one and the point is special. Its period defect $a-p$ equals that of the entire base. Thus the example obstructs descent of all specials without giving a strict numerical drop. The choice of fiber is existential.

For the above $W$, [a separate argument](../ZilberPink/BKUConstantGainSquare.lean) gives finiteness of complex optima from arithmetic competitors on the external square of $W$, for arbitrary $c$. The moving adjoint has full monodromy Lie algebra. The square of $V$ with one frozen fiber of $C$ locally represents the moving square. The [comparison of orbit drops](../ZilberPink/MovingFieldRank.lean) removes the period-zero factor, so specials of the moving square descend. Arithmetic competitors transfer from the square of $W$ to the moving square. This gives complex finiteness there and hence [finiteness for $W$](../ZilberPink/FrozenOneSquare.lean).

## One power for all complex inputs

Here is a [sufficient condition](../ZilberPink/BKUConstantGainCriterion.lean) for **any** $W$ on a stable smooth model. Fix a positive integer $n$. On $B^n$ take the joint system $J$ of the $n$ pullbacks of $W$. Assume both conditions below.

1. On every closed input in $B^n$, there are finitely many optima when candidates and competitors are both [restricted to arithmetic subvarieties](../ZilberPink/CMSweepCompetitors.lean).
2. Every singleton $y$ of $B^n$ has $\Delta_J(y)<n$.

Then $W$ has finitely many complex optima on every complex closed input in $B$. In the preceding case of a period-zero summand, any $n>c$ gives the second condition. Neither condition is proved for general $W$.

For any closed input, testing the second condition on $S^n$ gives finiteness of those optima that meet $S$. Assuming the first condition at every positive arity, [finiteness for the input is equivalent](../ZilberPink/BKUConstantGainSites.lean) to the existence of one such $n$ and one $S$ meeting each optimum. Tuples may repeat entries. The input and $S$ need not descend.

[Repeating slots and forgetting auxiliary parameters](../ZilberPink/BKUConstantGainProject.lean) transfers the arithmetic test to every positive lower power. Write the input as a fiber of a closed arithmetic family with variable coefficients. An optimum lifts to an optimal slice above the old parameters and slots. If the gain fails to increase, the dimension inequality for envelopes places the slice among [finitely many optima of minimum relative defect](../ZilberPink/BKUConstantGainSlices.lean). Infinitely many optima meeting $S$ would therefore allow [$n$ successive strict increases](../ZilberPink/BKUConstantGainFamily.lean) by choosing points of $S$. The resulting tuple would have gain at least $n$.

## The loss that must involve a larger factor

The [full period dimension result](TORI.md#sums-and-the-remaining-estimate) gives a stronger test. It allows retention of factors whose origin can have arbitrarily large orbit dimension. The explicit small-domain test below needs no such origin to be supplied.

On a smooth stable base, take a list $L$ of systems of one weight with positive period dimension. Write $K$ for the sublist of systems of generic orbit dimension at most one. Their joint variation has [arithmetic special subvarieties](../ZilberPink/BKUReturnSpecials.lean), even if its orbit dimension is large. The [locus of exceptional points for the arithmetic envelope](../ZilberPink/BKUResidualSmallList.lean) is empty on every input when $K=L$. This conclusion does not remove such lists from the arithmetic point estimate.

For any irreducible input $Y$, write $E(Y)$ for its arithmetic envelope. Let $x$ be a [residual point](../ZilberPink/BKUAnchorResidual.lean), with excess $b=a_L(Y)-a_L(x)-\dim E(Y)>0$. By definition, every irreducible closed subvariety between $E(x)$ and $E(Y)$ has source defect at least that of $E(Y)$. For a list $H$ let $\ell_H=a_H(Y)-a_H(x)$ be the loss of its joint system. Then [`residual_small_loss`](../ZilberPink/BKUResidualSmallList.lean) gives

$$
2\ \le\ b+\max\{\dim E(x),\ \dim E(Y)-p_K(E(Y))+p_K(E(x))\}\ \le\ \ell_L-\ell_K.
$$

The remaining loss is at most the sum over ordered pairs $U\in L\setminus K,\ T\in L$ of $\ell_{U,T}-\ell_T$ when $U\ne T$, and $\ell_U$ when $U=T$. Here each distinct system occurs only once in each index set. The sum can count a constraint more than once. The [upper bound](../ZilberPink/BKUResidualSmallPairs.lean) follows by successive insertion and subadditivity. At least one such pair has a positive contribution. Its second summand can be small or identical to the first.

The [lower bound extends](../ZilberPink/BKUResidualSmallLoss.lean) to $x\in Z\subseteq Y$ with source defect $e_L(Z)\le a_L(x)$, using $\dim E(Z)-\dim Z\ge1$ and the period extension of $Z$. If complex optima on $Y$ are finite, [`outside_of_finite`](../ZilberPink/BKUResidualSmallCert.lean) supplies one upper bound on clearing integers. For each residual point one can certify contributions totaling at least $1+b$ using this bound. The selected contributions may be smaller than the actual pair losses.

[`rational_iff_large_residual`](../ZilberPink/BKUResidualSmallEstimate.lean) proves that the rational point test is equivalent to the original arithmetic point estimate together with a residual estimate asking for a uniform bound on one such pair per residual point. This second estimate is only needed when $a_L(Y)-a_K(Y)>\max\{1,\dim E(Y)-p_K(E(Y))\}$. Its uniform bound remains open. The loss inequalities themselves require no finiteness hypothesis or arithmetic connection.

[A refinement](../ZilberPink/BKUJointResidual.lean) uses the sublist $R$ of terms with $r_U(Z)>0$. Write $K_R$ for the small terms of $R$ and $\ell_H(Z,Y)=a_H(Y)-a_H(Z)$. For every enlargement $Z$ as above,

$$
2\le \Delta_L(Z)-\Delta_L(Y)
  \le \ell_R(Z,Y)-\ell_{K_R}(Z,Y).
$$

Both members of a pair with positive contribution can therefore be taken in $R$, with the first of orbit dimension greater than one on the base. This is geometric detection. The uniform estimate in the equivalence uses the original list. [A criterion for emptiness of the residual locus](../ZilberPink/BKUJointObstruction.lean) allows a different arithmetic auxiliary list for each proper optimum in $Y$.
