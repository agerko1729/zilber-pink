# Classical bases and polarizable variations

[Conjecture](../ZilberPink/PureVariations/Statement.lean) · [Independence of choices and reductions](../ZilberPink/PureVariations/Conjecture.lean) · [Hodge tensors](HODGE-CLASSES.md) · [Open arithmetic estimate](../THEOREM.md#one-open-estimate-on-selected-conjugates) · [Print the statements](../CheckBKU.lean)

**Lean proves an equivalence of problems. The finiteness assertion is open.** `PureVariations.Conjecture` takes a smooth irreducible classical complex quasi-projective variety, a finite free integral local system, a filtration of one pure weight and a proper period map at the level specified below. It asks for finiteness of the maximal atypical special subvarieties. No projective embedding, lattice frames, Hodge numbers, splitting or specific polarization are part of the input.

Use `import ZilberPink.PureVariations.Statement` to inspect both formulations and their equivalence. `import ZilberPink.PureVariations.Conjecture` also includes the proofs about changes of presentation, Hodge components and arithmetic bounds.

## The underlying variety

[`ClassicalBase`](../ZilberPink/PureVariations/RegularGerms.lean) uses the complex points $X$, the Zariski topology and the rings of regular function germs $\mathcal O_x$. It requires the existence of a locally closed embedding into complex projective space inducing these rings. In each affine chart the regular germs are polynomial fractions regular at the point. Smoothness means regularity of every local ring. The ambient projective space uses Mathlib’s projectivization. Every coordinate model in the original conjecture gives such a base. Conversely, every such base admits a smooth coordinate model.

The [classical topology](../ZilberPink/PureVariations/RegularGerms.lean) is recovered from Zariski neighborhoods and the values of regular scalar germs. A germ of a map from a complex ball into $X$ is holomorphic if it is continuous at the center for the Zariski topology on $X$ and pulls all regular scalar germs there back to analytic germs. The [comparison](../ZilberPink/PureVariations/ClassicalTopology.lean) gives classical continuity and ordinary holomorphic coordinates of the correct dimension, with holomorphic changes of coordinates. These descriptions agree in every compatible projective embedding.

## The integral variation

Compare [Cattani, Definition 7.3.4 and the following polarization condition](https://webusers.imj-prg.fr/~fouad.elzein/Hodge.pdf#page=323). [`isVariation_iff_integral`](../ZilberPink/PureVariations/Sections.lean) characterizes [`IsVariation`](../ZilberPink/PureVariations/FlatCoordinates.lean) by the following conditions.

- Locally, the [sheaf of abelian groups](SHEAVES.md#the-local-system) is constant with a finite free integral fiber.
- The filtration on the complexified stalks is finite and decreasing. In weight $w$, $F^p$ and $\overline{F^{w+1-p}}$ are complementary. A flat integral bilinear form of parity $(-1)^w$ satisfies the [polarization conditions](../ZilberPink/PureVariations/Fibers.lean). A common weight-dependent sign is absorbed in the form. The lattice need not be self-dual.
- Every vector of $F_x^p$ extends to a local holomorphic section of $F^p$. The derivative of each such section in a flat marking takes values in $F_x^{p-1}$.

A rational polarization gives the same class of inputs. Take a common denominator of its matrix at one point. The [set of pairing values on pairs of lattice vectors](../ZilberPink/PureVariations/Sections.lean) is locally constant, so that denominator works everywhere.

[Opposition](../ZilberPink/PureVariations/Opposed.lean) gives a basis of pure types at each point. [Holomorphic generation](../ZilberPink/PureVariations/Holomorphic.lean) makes each step’s dimension lower semicontinuous. Its conjugate complement has the same property, so the dimension is locally constant and hence constant. [One holomorphic basis](../ZilberPink/PureVariations/Subbundles.lean) presents all filtration steps locally with a common list of indices. The pure splitting itself need not be holomorphic.

## Why choices cannot change the answer

At a reference point $z$, record the level by its set $A$ of transformations of the complexified stalk. [`ProperFamily`](../ZilberPink/PureVariations/Statement.lean) requires the matrix subgroup to contain monodromy, be neat, have finite index in the integral generic group and lie in its real identity component. It requires the period map at this level to be proper.

[`HasFamily D z A C`](../ZilberPink/PureVariations/Statement.lean) says that some marked realization of the filtered lattice $D$ at this level gives the family $C$. Every valid input has a marked realization. Each realization identifies the subgroup uniquely from $A$. A change of lattice marking conjugates the subgroup. A change of projective presentation gives an identity pullback of the atlas. Thus whenever $C$ exists, it is unique and can be computed in **any** realization. Different polarizations are allowed. This does not compare unrelated levels or guarantee that every input has a proper map at such a level.

The membership theorem identifies special subvarieties as components of simultaneous [Hodge tensor loci](HODGE-CLASSES.md#from-tensors-to-special-subvarieties). It includes period dimension zero and both clauses of [Baldi, Klingler and Ullmo, Definition 2.2](https://arxiv.org/pdf/2107.08838#page=4). The singularity test concerns the **whole** image of the member at the specified level.

## Scope

`conjecture_iff_bku` and `conjecture_iff_fourth_orbits` identify the unmarked proposition with the [coordinate conjecture](../ZilberPink/BKUStatement.lean) and with the same open arithmetic bound. `conjecture_iff_proper_levels` gives a further equivalence with finiteness and a proper Zariski closed union for all proper maps at the broader arithmetic levels. Singularities are computed anew at each level.

This comparison covers individual variations on classical varieties. It does not construct scheme analytification, an equivalence of categories of variations, a compactification making the period map proper or a regular algebraic filtered connection. It uses torsion-free lattices and one pure weight. See [BKU, §4.1](https://arxiv.org/pdf/2107.08838#page=12) for broader conventions on weights.
