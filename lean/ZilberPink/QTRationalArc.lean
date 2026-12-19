import ZilberPink.QTRational
import ZilberPink.QTLocalArc

/-!
# Relative separation along rational trajectories
-/

namespace ZilberPink.Separation

open Filter
open scoped Topology

variable {n d : ℕ} {F : Fin n → AlgPol n} {D : AlgPol n} {γ : ℂ → Fin n → ℂ}
  {S T : Set (Fin d → ℂ)}

theorem FollowsRational.testJetBound (h : FollowsRational γ F D) (hx : ∀ i, IsAlgebraic ℚ (γ 0 i))
    (e : Fin d → Fin n) (ho : TestOrderBound S (fun z => γ z ∘ e)) :
    TestJetBound S (fun z => γ z ∘ e) :=
  h.withInverse.testJetBound (polynomialField_alg F D) (withInverse_alg D hx) (Fin.succ ∘ e) ho

theorem FollowsRational.closure_separatedOn (h : FollowsRational γ F D)
    (hx : ∀ i, IsAlgebraic ℚ (γ 0 i)) (e : Fin d → Fin n)
    (hm : MultiplicityBound γ) (he : GermDense S (fun z => γ z ∘ e))
    (hs : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ S) (ht : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ T) :
    (γ 0 ∘ e) ∈ closure {x ∈ T | SeparatedOn S x} :=
  h.withInverse.closure_separatedOn_of_order (polynomialField_alg F D) (withInverse_alg D hx)
    (Fin.succ ∘ e) (hm.testOrderBound e he) hs ht

end ZilberPink.Separation
