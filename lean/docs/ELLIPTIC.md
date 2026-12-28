# A polynomial bound for the least elliptic match index

See also [prescribed Hecke classes, constant elliptic factors and modular Mordell–Lang](MODULAR-ORBITS.md).

[Finiteness at bounded Weil height on complex bases](COMPACT-COUNTS.md#bounded-weil-height-on-complex-bases) · [André–Oort and applications](ANDRE-OORT.md)

The [Lean theorem](../ZilberPink/Elliptic/Estimate.lean) proves the [elliptic field estimate](../ZilberPink/IsogenyHeightField.lean). The uniform estimate for general variations in [the main conjecture](../THEOREM.md#uniform-projector-bounds-for-pairs) remains open.

## Statement and consequences

Let $K$ be a number field, $\sigma:K\hookrightarrow\mathbb C$ an embedding, and $x,y\in K\setminus\{0,1\}$ Legendre parameters. Fix periods $\tau,\upsilon$ in the upper half-plane with the corresponding modular invariants. The [match index](../ZilberPink/IsogenyHeightIndex.lean) is the least positive determinant of an integral matrix taking $\tau$ to $\upsilon$ by a fractional linear transformation. It is zero if there is no match. It depends only on the two modular invariants.

There exist an absolute $C>0$ and $k\in\mathbb N$ such that

$$
\operatorname{matchIndex}(\sigma x,\sigma y)
\le C\bigl([K:\mathbb Q](2+h(x)+h(y))\bigr)^k.
$$

Here $h$ is [absolute logarithmic height](../ZilberPink/LineApproxAbsolute.lean). The quantifiers include all embeddings and CM pairs. The proof gives no numerical values for $C,k$ and makes no assertion about the field of definition of an algebraic isogeny.

The [consequences and an example](../ZilberPink/Elliptic/Consequences.lean) are in the namespace `ZilberPink.Legendre.IsogenyHeight`.

- `ellipticSum_bases` bounds the intrinsic height of a subvariety $Z$ defined over the algebraic numbers and gives simultaneous tensor basis bounds at its group-generic points. The base is smooth and stable over the algebraic numbers. The bounds have the form $(2+\operatorname{chartCost}(Z))^t$.
- `ellipticSum_comparison` gives height comparison on every fixed power of a finite integral elliptic sum with a stable parameter model. It allows fixed factors.
- `exists_matchIndex_three` proves that with $x=3$ fixed, **every positive integer** is the match index of some algebraic $y$. Its field may vary. A uniform bound on all individual matches would be false. The [projector estimate](FACTORS.md) only asks for some witness at points of sufficiently large loss.

The [finiteness implication](../ZilberPink/Elliptic/Consequences.lean) still requires interior estimates on jets and a boundary comparison on the moving powers. Neither follows here from the bound in terms of chart cost.

## Proof in the non-CM case

1. [Choose reduced periods](../ZilberPink/Elliptic/Reduction.lean) and a matrix $A$ with bottom row $(c,d)$ and minimum positive determinant $N$. Lean uses $J=j-768$. The field and height bounds for $J$ follow from the Legendre formula for $j$.
2. [Prove rationality](../ZilberPink/Elliptic/Discriminant.lean) of $s=\Delta(A\tau)/((c\tau+d)^{12}\Delta(\tau))$ over the two invariants. An integral equation with coefficientwise degree bounds controls finite places. The [height bound](../ZilberPink/Elliptic/Height.lean) is $h(s)\le h(J(\upsilon))+6\log N+O(1)$. A twelfth root compares the rescaled differentials. [The two rescaled Weierstrass models, marked point coordinates and multiplier](../ZilberPink/Elliptic/Model.lean) together require at most a factor of $1728$ in field degree.
3. [Clear denominators and solve the initial Taylor equations](../ZilberPink/Elliptic/CoefficientSize.lean) for a nonzero integer polynomial of degree at most $L$ in each of three variables. The equations hold on lines of arbitrary finite slope through a chosen triple of marked points. The [choice of $L$](../ZilberPink/Elliptic/Parameters.lean) precedes any choice of a later order.
4. Suppose $H$ is the first surviving order. [Translation by a period](../ZilberPink/Elliptic/Slopes.lean) takes a line of slope $u$ to one of slope $u+n(u-\tau)/(t-n)$ near each integer $n$. The full order of vanishing is available on that line too. [Interpolation on a disk with holes](../ZilberPink/Elliptic/Interpolation.lean) then makes the order-$H$ coefficient, a polynomial in the slope, very small near $\tau$.
5. Multiply the coefficient by the $H$-th power of the source dilation and clear its denominator. [Take the norm over the number field](../ZilberPink/Elliptic/Norm.lean). The resulting nonzero integer polynomial $P$ has many roots near $\tau$, counted with multiplicity. The first nonzero coefficient in $T$ of [the resultant](../ZilberPink/Elliptic/Resultant.lean) of $P(X)$ and $P(X+T)$ controls differences between **unequal** root values. One nearby root must have [large multiplicity and small arithmetic cost](../ZilberPink/Elliptic/SmallDisk.lean). This contradicts [uniform separation of non-CM periods](../ZilberPink/Elliptic/Separation.lean) from algebraic approximants. The separation proof uses a polynomial in two elliptic coordinates with a bounded first surviving order. No such upper bound is needed in the three-variable proof.
6. All orders vanish. [Analytic continuation and specialization](../ZilberPink/Elliptic/Relation.lean) give a bivariate relation. Counting distinct period translates in both directions gives a match of determinant at most $L^4$. Since $L$ grows at most polynomially in the original arithmetic cost plus $\log N$, the term involving $\log N$ can be absorbed. The [CM case](../ZilberPink/IsogenyHeightField.lean) uses a separate discriminant estimate.

## Prior work and checking

Polynomial bounds for degrees of elliptic isogenies are classical. See [Masser and Wüstholz, *Estimating isogenies on elliptic curves*](https://doi.org/10.1007/BF01231178) and [Gaudron and Rémond, *Théorème des périodes et degrés minimaux d’isogénies*](https://ems.press/journals/cmh/articles/12625). [Theorem 1.4 and the discussion in the introduction](https://arxiv.org/pdf/1105.1230#page=4) give explicit estimates and discuss the work of the Chudnovskys, David and Pellarin. This project proves the period formulation above from its Lean library and Mathlib. It claims no priority for an isogeny estimate and imports no cited result as an axiom.

See the [definition of FieldEstimate](../ZilberPink/IsogenyHeightField.lean) and its [proof, fieldEstimate](../ZilberPink/Elliptic/Estimate.lean). [Build and verify](../README.md#run-the-checks) to audit the transitive axioms and replay the kernel.
