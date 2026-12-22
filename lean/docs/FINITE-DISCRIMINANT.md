# Separation of the modular discriminant at finite places

[Rational modular curves](RATIONAL-CURVES.md) · [Proofs by topic](README.md)

## What Lean proves

Fix an algebraic number $t$. The classical invariant is $j=t+768$. Write $P_n$ for [`DiscPart.poly n`](../ZilberPink/HeckeRatio/Truncation.lean), and for $t\ne0$ put

$$
D_n(t)=\frac{P_n(t)}{t^{n+1}}.
$$

This is `DiscPart.part n t / t`. The extra division by $t$ matters. The polynomial $P_n$ is the polynomial part at the cusp of $(j-768)^{n+1}\Delta$, where $\Delta=\eta^{24}$ has leading coefficient $1$ in $q=e^{2\pi i\tau}$.

[`Schneider.Tate.finite_discriminant_bound`](../ZilberPink/FiniteDiscriminant/Separation.lean) gives a positive integer $C_t$. Suppose $\beta$ belongs to a number field of degree at most $m$ and some integer $1\le a\le 2^m$ makes $a\beta$ integral with all its complex conjugates of absolute value at most $2^m$. Then for every valuation subring $V$ of $\mathbb C$ excluding $t$,

$$
t^n\bigl(\beta-D_n(t)\bigr)\notin V
\qquad\text{whenever}\qquad n\ge C_t(1+m)^{224}.
$$

The same constant works for all such rings. For an algebraic integer $t$ there are none. The case $t=1/2$ applies at the prime $2$. The proof gives no numerical value for $C_t$.

## Analytic interpretation

Choose a finite place $v$ of a number field containing $t$ and $\beta$ with $|t|_v>1$. The Tate parameter $q$ with $|q|_v<1$ and $j(q)=t+768$ is obtained by inverting the power series $1/(j(q)-768)=q+24q^2+\cdots$. The series $\Delta(q)=q\prod_{r\ge1}(1-q^r)^{24}$ then starts with $t^{-1}-48t^{-2}+\cdots$. See [Silverman, *The Arithmetic of Elliptic Curves*, p. 444](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=455) for the Tate curve conventions.

The series being inverted has integer coefficients and linear coefficient $1$, so its compositional inverse has integer coefficients. With $u=1/t$ write $\Delta(q(u))=\sum_{i\ge 1}c_i u^i$ in $\mathbb Z[[u]]$. The complex cusp limits defining $P_n$ recover the successive coefficients, giving $P_n(T)=\sum_{i=1}^{n+1}c_iT^{n+1-i}$. Thus the tail in the completed field has absolute value at most $|t|_v^{-n-2}$. Indeed `DiscPart.part_close` gives $t^{n+2}(D_k-D_n)\in V$ for $k\ge n$. Embed the number field in $\mathbb C$ and extend the place to a valuation ring there contracting to the original ring. Apply the Lean bound with $n=C_t(1+m)^{224}$. In the completion of the number field, the tail is strictly smaller than $|t|_v^{-n}$. The ultrametric inequality gives

$$
|\beta-\Delta(q)|_v > |t|_v^{-C_t(1+m)^{224}}.
$$

If $\alpha=\Delta(q)$ were algebraic over $\mathbb Q$ in the completion $K_v$, take $L=K(\alpha)\subset K_v$. Embed $L$ in $\mathbb C$ over $K$ and apply the argument to the restriction of $v$ to $L$. The integral coefficients make the truncations compatible with the embedding. The degree and size hypotheses on $\beta=\alpha$ hold for some $m$. Thus $\Delta(q)$ is transcendental over $\mathbb Q$. **The passage to a completion, the identification with the convergent Tate product, and this analytic corollary are explanatory and remain outside the Lean statement.** The Hecke application uses only the finite truncations.

## Proof

1. Sufficiently near the complex cusp, express $(2\pi i)^{-2}\wp_\tau(1/2+z/(2\pi i))$ as a [quotient of Jacobi series](../ZilberPink/FiniteDiscriminant/Jacobi.lean). Its first derivative vanishes at zero. Truncate the series and the inverse expansion of $q$. Identities for the cleared derivatives transfer from the complex cusp to $V$ by polynomial evaluation at $1/t$. The sample denominator $B$ has $B(0)\ne0$ and $48/B(0)\in V$, which allows residue characteristics $2$ and $3$.
2. If $\beta$ approximates $D_n(t)$ too closely, [choose compatible roots](../ZilberPink/FiniteDiscriminant/Arithmetic.lean) of the two invariant equations and the Weierstrass cubic. For fixed $g^3=(4/3)^3j$ and $h^2=(8/27)^2(j-1728)$, the scale satisfies $(2\nu)^{12}=\beta$. This factor of $2$ makes $1728(\nu^4g)^3=j\beta$ and $46656(\nu^6h)^2=(j-1728)\beta$. All possible cubic roots give algebraic initial values with zero derivative.
3. A small integer relation makes many initial derivatives of a polynomial in an exponential and the scaled elliptic coordinate vanish. On the truncated Jacobi side, a monic polynomial annihilates the low integral frequencies. The other frequencies have high valuation. This recurrence and a Liouville bound force further exact vanishing. A [complex multiplicity estimate](../ZilberPink/EllipticPeriods/Multiplicity.lean), valid also at a ramification point, contradicts it. The precision exponent $112$ doubles because bounding $\nu$ from $\beta$ costs a quadratic increase in the size parameter.

## Prior work

[Bertrand, *Séries d’Eisenstein et transcendance*, Theorem 2 (1976)](https://www.numdam.org/article/BSMF_1976__104__309_0.pdf#page=3) proved the qualitative obstruction to simultaneous algebraicity of $E_4$ and $E_6$ using Jacobi–Tate functions. [Bertrand, *Fonctions modulaires et indépendance algébrique (II)*, Theorem 2 (1979)](https://www.numdam.org/article/AST_1979__61__29_0.pdf#page=4) gave a quantitative estimate for $\theta j$ at algebraic $j$, where $\theta=q\,d/dq$. The classical identity $(\theta j)^6=j^4(j-1728)^3\Delta$ relates that estimate to this problem. Lean derives the finite estimate without assuming either theorem. The exponent $224$ records the precision losses in this proof and carries no claim of optimality.
