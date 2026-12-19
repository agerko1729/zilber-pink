import ZilberPink.ScottCircuit
import ZilberPink.ScottIrreducible

/-!
# A positive rigidity index forces global similarity

This is the sufficient direction of the genus-zero criterion using Scott's inequality
on the Hom representation. It works over an arbitrary field.
-/

namespace ZilberPink.Scott

open Function Module Set

variable {K G : Type} [Field K] [Group G] {r n : ℕ}
    {a : Fin n → G} (c : Circuit a) {ρ τ : G →* Mat K r}

include c in
theorem Circuit.similar (hρ : Irreducible ρ) (hr : ∑ i, codim (ρ (a i)) < 2*(r*r))
    (h : ∀ i, ∃ X, IsUnit X ∧ τ (a i) * X = X * ρ (a i)) :
    ∃ X, IsUnit X ∧ ∀ g, τ g * X = X * ρ g := by
  by_contra hn
  have hf (X : Mat K r) (he : ∀ g, τ g * X = X * ρ g) : X = 0 := by
    by_contra hX
    exact hn ⟨X,hρ.isUnit_of_source hX he,he⟩
  have hb (Y : Mat K r) (he : ∀ g, ρ g * Y = Y * τ g) : Y = 0 := by
    by_contra hY
    obtain ⟨u,rfl⟩ := hρ.isUnit_of_target hY he
    refine hn ⟨↑(u⁻¹),Units.isUnit _,fun g => ?_⟩
    apply u.isUnit.mul_left_cancel
    rw [← mul_assoc,← he,mul_assoc,Units.mul_inv,mul_one,← mul_assoc,Units.mul_inv,one_mul]
  apply Nat.not_le.mpr hr
  refine (c.bound ρ τ hf hb).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨X,hu,he⟩ := h i
  exact rank_le_of_similarity hu he

end ZilberPink.Scott
