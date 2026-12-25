# Which dimensions survive conjugation?

[Formal target](../THEOREM.md) · [Statements and axioms](../CheckBKU.lean) · [Global counting theorem](GLOBAL-COUNTS.md)

**The general conjecture remains open in this library.** For every variation, Lean proves invariance of period dimension and of the orbit dimension contributed by monodromy. For the classes below it also proves invariance of the full Hodge orbit dimension. In those classes the [polynomial denominator estimate](GLOBAL-COUNTS.md#two-open-arithmetic-tests) alone is equivalent to finiteness of source optima on all closed inputs.

## One field for all subvarieties

Fix a smooth irreducible quasi-projective complex coordinate model $B$ and a polarizable integral variation $V$ of one pure weight. For each irreducible Zariski-closed $Y\subseteq B$ write

- $p(Y)$ for the period dimension, measured by the maximum local rank of the period map,
- $m(Y)$ for the dimension of the orbit of the generic filtration under connected algebraic monodromy on $Y$,
- $a(Y)$ for the dimension of its orbit under the generic Mumford–Tate group on $Y$.

These are complex dimensions, with $p\le m\le a$. For singular $Y$, compute $m(Y)$ on a smooth model mapping dominantly to $Y$. [The value is independent of the model](../ZilberPink/BKUJointRestriction.lean). The algebraic groups themselves can have larger dimension. Both $m$ and $p$ vanish at a point, while $a$ can be positive.

[`conjugate_dimensions`](../ZilberPink/ModelConjugation/Dimensions.lean) gives a finitely generated field $K\subseteq\mathbb C$, possibly of positive transcendence degree, such that every automorphism $\sigma$ of $\mathbb C$ over $K$ acts on the projective coordinates of $B$ and

$$p(\sigma Y)=p(Y),\qquad m(\sigma Y)=m(Y)$$

simultaneously for **all** $Y$. The variation on both sides is the same $V$. Fixing coefficients for a closed input $D$ as well preserves its weak optima, computed with $m(Y)-\dim Y$. At points, the two equalities alone give no information on the Hodge dimension $a$.

## Full Hodge orbit dimension

`DomainInvariant V` means that after fixing finitely many coefficients, $a(\sigma Y)=a(Y)$ for every action and every $Y$. [`parameters_action`](../ZilberPink/ModelConjugation/Models.lean) always supplies the coordinate actions after adjoining finitely many more coefficients. Lean proves this comparison in the following cases.

- [`invariant_filling`](../ZilberPink/ModelConjugation/Filling.lean) assumes $p(B)=a(B)$. This is a dimension equality. Fibers can have positive dimension and the result includes subvarieties in the critical locus. Regular pullbacks inherit the comparison even if the period image on the new base has smaller dimension.
- [`invariant_source_sum`](../ZilberPink/ModelConjugation/Stationary.lean) treats finite sums of the same weight. Each summand is stationary ($p(B)=0$) or a regular pullback of a filling system. The periods of the summands can be correlated.
- [`RegularFactors.of_moving` and `.of_adjoint`](../ZilberPink/ModelConjugation/Factors.lean) allow arbitrary fixed parts. It suffices that $p(B)=m(B)$, or that actual global adjoint subsystems span a space containing the monodromy Lie algebra and each nonstationary subsystem comes from a filling source. The resulting `RegularFactors` condition passes to regular pullbacks and same-weight sums.
- [`SmallIdeals.invariant`](../ZilberPink/ModelConjugation/Factors.lean) applies if, at one marking, every nonzero rationally simple monodromy ideal has orbit dimension at most one on the filtration. Loops may permute the ideals. This test includes the [case of individually rational three-dimensional ideals](../ZilberPink/ModelConjugation/Ideals.lean).

For a filling system the proper-map conclusion at an arithmetic level on the **entire base** was already [proved](../ZilberPink/BKUCases.lean). The comparison is useful on arbitrary closed inputs and on smaller period images. For example, it applies to the sum of elliptic systems pulled back along several regular maps from a complex curve to the Legendre line. Its conclusion is uniform along the curve even if the joint period image has large codimension.

### Maximal proper special members

Suppose a finite family of period tests detects monodromy loss as in [`DetectsMonodromy`](../ZilberPink/Geometric/Positive.lean). After fixing finitely many coefficients, [`conjugate_maximal`](../ZilberPink/ModelConjugation/MaximalSpecial.lean) preserves the family of maximal proper special subvarieties passing the tests and their Hodge orbit dimensions. Outside a finite exceptional family the orbit loss equals the source codimension. The exceptional members can be fixed by adjoining their defining coefficients.

In the [frozen-pair test](MOVING-PERIODS.md#which-frozen-pairs-still-need-arithmetic-comparison), when $W$ has full monodromy, `transport_iff_except_projected` narrows the strict-drop transport test. It removes pairs admitting a witness whose **entire second projection** lies in a tested maximal member. The witness must have shared rank plus the Hodge orbit loss on that member strictly larger than the base dimension. Containment of a single point of the projection is insufficient. The denominator test is unchanged. General isolated pairs of maximal individual ranks remain unresolved.

## What remains

[`BKU.conjecture_iff_remaining_arithmetic`](../ZilberPink/ModelConjugation/Criterion.lean) retains the [single weight-zero system tests](../ZilberPink/GlobalCounts/Criterion.lean). On the irreducible inputs $Y$ it suffices to test

$$0<\dim Y=p(Y)<m(Y).$$

Indeed $a-m$ can only increase on passage to a subvariety. For a source-optimal singleton $\{x\}$ in $Y$ one has $a(Y)-m(Y)\le a(x)<a(Y)-\dim Y$.

1. The **degree estimate** remains necessary on these inputs. For each finitely generated coefficient field, bound the Lie projector denominator of every optimal point of finite relative degree polynomially in that degree.
2. **Transport of strict defect drop** remains to be shown only when the ambient system has a rationally simple monodromy ideal of filtered rank at least two and fails `RegularFactors`. After fixing finitely many coefficients, the required inequality is $a(\sigma x)<a(Y)-\dim Y$ whenever $\sigma x\in Y$. This is weaker than invariance of $a$.

There is no assertion here that either remaining condition holds in general. The comparison does not identify conjugate rational tensors, preserve the integral projector or establish the arithmetic estimates of the manuscript.

## Arithmetic and geometric degree together

Let $O$ be the source optima or the period optima in a fixed closed input. Alternatively, let $O$ be the maximal members of the **full** BKU atypical family for a proper period map at a [domain level](../ZilberPink/IntegralPresentation.lean) containing monodromy.

Under `DomainInvariant V` the [orbit criterion](../ZilberPink/ModelConjugation/Orbits.lean) gives a single finitely generated field $K$ such that every $Y\in O$ has finite orbit $O_K(Y)\subseteq O$. This conclusion holds over every finitely generated enlargement of $K$. The field can depend on the input and on the level. For the atypical family it fixes equations for the closed preimage of the singular part of the period image. Specialness and the numerical test are invariant as well.

In each case, over any such field, $O$ is finite if and only if there are $A,k\in\mathbb N$ with

$$D(Y)\le A(1+|O_K(Y)|\deg Y)^k\qquad\text{for every }Y\in O.$$

Here $D$ is the least positive denominator of the polarization-orthogonal projector onto the full Mumford–Tate Lie algebra, computed on the integral endomorphism lattice at a point of maximal group dimension in $Y$. The exponent and coefficient can depend on $O$ and $K$. The [geometric degree](GLOBAL-COUNTS.md#what-degree-means-here) is invariant on the orbit. The [orbit size](../ZilberPink/ModelConjugation/Degree.lean) equals the joint degree over $K$ of a suitably chosen tuple of coefficients giving homogeneous equations for $Y$. The proof separates outside points by homogeneous equations fixed by the stabilizer of $Y$. Noetherianity gives finitely many sufficient equations. Countability of the family forces the tuple orbit to be finite.

To see why the polynomial would suffice, put $N=|O_K(Y)|\deg Y$. This is the sum of geometric degrees over the orbit. The assumed bound applies to **every** member of the orbit with the same $N$. The global subpower theorem then gives $N\le C\sqrt N$. So $N$, and hence the denominator, are bounded independently of $Y$. Counting at that cutoff proves finiteness. This reasoning requires no equality of denominators on conjugate members.

Without `DomainInvariant`, [`conjecture_iff_orbit_bound`](../ZilberPink/ModelConjugation/Orbits.lean) gives an alternative universal test with the same level and properness assumptions as the BKU conjecture. Both containment of all maximal atypical orbits in the family and the displayed polynomial bound must hold over one finitely generated field of definition of the base. Orbit containment is a separate hypothesis of this test.

## Proof of the comparison

1. [Horizontal germs](../ZilberPink/ModelConjugation/Leaves.lean). Fix coefficients of algebraic Pfaffian equations and the incidence conditions for each possible moving dimension. Conjugate the Zariski closure of a lifted germ and the algebraic tangent equations. Integrate the resulting directions at a point of locally maximal rank. The new immersed projection is Zariski dense in the conjugate input. The [period-graph dimension bound](PERIOD-GRAPHS.md) bounds its moving dimension. Apply the inverse automorphism for equality. Period dimension follows from dimensions of contracted subvarieties. Noetherian induction supplies one finite coefficient set across the smooth pieces.
2. [A specified center](../ZilberPink/ModelConjugation/Returns.lean). For a submersive point of orbit dimension zero, a rational group element fixing its flag gives a correspondence through the diagonal, dominant on both sides. Restrict the second parameter to a slice complementary to the vertical tangent space. The difference of the projected velocities is then injective on a space of dimension $\dim B$.
3. [Secants](../ZilberPink/ModelConjugation/Secants.lean). Passing to the Zariski closure of scaled secants retains the center and its limiting directions under conjugation. [Arcs and chart limits](../ZilberPink/ModelConjugation/Directions.lean) recover directions even at a singular point of the conjugated correspondence. Since $m(B)=a(B)$ and both projections are [dominant](../ZilberPink/ModelConjugation/Dominance.lean), the full orbit dimension on the correspondence equals the moving dimension on each side of the conjugation. Different directions may be controlled by different rational groups. [Baire and linear algebra](../ZilberPink/ModelConjugation/Flags.lean) give one group controlling all flag velocities from the chosen transverse space. At a submersive conjugate center the difference of the velocities exhausts the rank bound, leaving no diagonal orbit direction.
4. [Propagation](../ZilberPink/ModelConjugation/Propagation.lean). Fix equations for the complement of a [nonempty Zariski open of submersive points](../ZilberPink/ModelConjugation/Submersion.lean). A special member through a point there has $a=p$ by rank-nullity and the special codimension inequality. Nearby points of orbit dimension zero on that member and monotonicity of $a-m$ give the rank inequality at the original point. Rational translates and dominant correspondences relate every other point to the chosen open. Apply the inverse automorphism and take maxima on subvarieties.
5. [Stationary factors](../ZilberPink/ModelConjugation/Stationary.lean). Ranks of correlated sums need not add. Freeze suitable filling systems at finitely many points. Finiteness of the relevant restrictions of a fixed semisimple Lie algebra lets the proof compare rank increments using these frozen systems. The [ideal argument](../ZilberPink/ModelConjugation/Factors.lean) uses level covers of smooth pieces and Noetherian induction to allow permutation of small ideals.

## Prior work

[Klingler, Otwinowska and Urbanik, Proposition 3.1](https://arxiv.org/pdf/2010.03359#page=8) compare complex algebraic monodromy groups by twisting regular algebraic connections, and deduce conjugacy of weakly special subvarieties. The Lean proof here uses horizontal incidence to compare numerical dimensions for a fixed variation over a sufficiently large coefficient field.

There is also a classical explanation in the filling case. The generic period differential is surjective onto the domain tangent space. Horizontality and Hodge symmetry then give [Shimura type](https://arxiv.org/pdf/1711.09387#page=11). For the algebraicity of the period map at a suitable arithmetic level and the role of Hecke correspondences see [Baldi, Klingler and Ullmo, §§3.5 and 4.3](https://www2.mathematik.hu-berlin.de/~klingleb/papiers/BKUv4.pdf#page=9). In a Shimura variety the Mumford–Tate subdatum of a lift of $x$ gives the smallest special subvariety through $x$, of dimension $a(x)$. See the [argument of Ullmo and Yafaev, Lemma 2.1](https://ullmo.ihes.fr/publications/UllmoYafaevSept2013.pdf#page=8). [Orr, Corollary 5.3](https://arxiv.org/pdf/1812.06819#page=11) gives preservation of specialness on the canonical model by conjugation over the ambient reflex field. One can fix the coefficients of the map, the chosen component and a finite cover as well. Applying conjugation in both directions then preserves the smallest special dimension. The Lean proof uses neither canonical models nor the Hodge conjecture. No priority is claimed.

The finiteness comparison uses the Galois-orbit counting principle of the Pila–Zannier strategy, as in [Habegger and Pila](https://arxiv.org/pdf/1409.0771#page=2). See also the [comparison with Urbanik’s degree estimates](GLOBAL-COUNTS.md#relation-to-previous-work). The required lower bound on the total geometric degree of an orbit at a given complexity is still a hypothesis.
