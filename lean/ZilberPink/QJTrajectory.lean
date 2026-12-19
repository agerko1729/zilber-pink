import ZilberPink.QJMultiplicity
import ZilberPink.QKRadical

/-!
# Polynomial multiplicity bounds and separated points on projected trajectories

Uniform radical exponents give the needed multiplicity bound
in every finite dimension. Relative separation additionally
uses the algebraic starting point and the density of the
projected germ in the specified affine locus.
-/

namespace ZilberPink.Separation

open Filter MvPolynomial
open scoped Topology

variable {n d : ℕ} {A : PolyField n} {γ : ℂ → Fin n → ℂ}
  {F : Fin n → AlgPol n} {D : AlgPol n} {S T : Set (Fin d → ℂ)}

theorem Follows.multiplicityBound (h : Follows γ A) : MultiplicityBound γ :=
  h.multiplicityBound_of_radicalBound (radicalBound n)

theorem FollowsRational.multiplicityBound (h : FollowsRational γ F D) : MultiplicityBound γ :=
  h.multiplicityBound_of_radicalBound (radicalBound (n+1))

theorem Follows.closure_separatedOn_of_dense (h : Follows γ A)
    (hA : ∀ i j, IsAlgebraic ℚ ((A i).coeff j)) (hx : ∀ i, IsAlgebraic ℚ (γ 0 i))
    (e : Fin d → Fin n) (he : GermDense S (fun z => γ z ∘ e))
    (hs : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ S) (ht : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ T) :
    (γ 0 ∘ e) ∈ closure {x ∈ T | SeparatedOn S x} :=
  h.closure_separatedOn hA hx e h.multiplicityBound he hs ht

theorem FollowsRational.closure_separatedOn_of_dense (h : FollowsRational γ F D)
    (hx : ∀ i, IsAlgebraic ℚ (γ 0 i)) (e : Fin d → Fin n)
    (he : GermDense S (fun z => γ z ∘ e))
    (hs : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ S) (ht : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ T) :
    (γ 0 ∘ e) ∈ closure {x ∈ T | SeparatedOn S x} :=
  h.closure_separatedOn hx e h.multiplicityBound he hs ht

end ZilberPink.Separation
