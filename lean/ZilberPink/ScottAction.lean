import ZilberPink.ScottMatrices

/-!
# The Hom representation and its trace dual
-/

namespace ZilberPink.Scott

open Function Module Set

variable {K G : Type} [Field K] [Group G] {r : ℕ}
local notation "W" => Mat K r

variable (ρ τ : G →* Mat K r)

noncomputable def act (g : G) : W →ₗ[K] W :=
  (LinearMap.mulRight K (ρ g⁻¹)).comp (LinearMap.mulLeft K (τ g))

theorem act_apply (g : G) (X : W) : act ρ τ g X = τ g * X * ρ g⁻¹ := rfl

@[simp] theorem act_one (X : W) : act ρ τ 1 X = X := by simp [act_apply]

theorem act_mul (g h : G) (X : W) : act ρ τ (g*h) X = act ρ τ g (act ρ τ h X) := by
  simp only [act_apply,mul_inv_rev,map_mul,mul_assoc]

theorem act_eq_iff (g : G) (X : W) : act ρ τ g X = X ↔ τ g * X = X * ρ g := by
  rw [act_apply]
  constructor
  · intro h
    have : τ g * X * ρ g⁻¹ * ρ g = X * ρ g := congrArg (· * ρ g) h
    rwa [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at this
  intro h
  rw [h,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem act_trace (g : G) (X Y : W) :
    ((act ρ τ g X) * Y).trace = (X * act τ ρ g⁻¹ Y).trace := by
  rw [act_apply,act_apply,inv_inv,mul_assoc,mul_assoc,Matrix.trace_mul_comm (τ g),mul_assoc]

theorem act_inv (g : G) (X : W) (h : act ρ τ g X = X) : act ρ τ g⁻¹ X = X := by
  nth_rw 1 [← h]
  rw [← act_mul,inv_mul_cancel,act_one]

theorem act_fixed {X : W} {S : Set G} (hs : Subgroup.closure S = ⊤)
    (hf : ∀ g ∈ S, act ρ τ g X = X) (g : G) : τ g * X = X * ρ g := by
  apply (act_eq_iff ρ τ g X).mp
  have hg : g ∈ Subgroup.closure S := hs.symm ▸ Subgroup.mem_top g
  exact Subgroup.closure_induction (p := fun g _ => act ρ τ g X = X) hf (act_one _ _ _)
    (fun g h _ _ e f => by dsimp only at e f ⊢; rw [act_mul,f,e]) (fun g _ e => act_inv ρ τ g X e) hg

theorem codim_conj (g h : G) : codim (ρ (g*h*g⁻¹)) ≤ codim (ρ h) := by
  have hi : Injective (act ρ ρ g) := LeftInverse.injective (g := act ρ ρ g⁻¹)
    (fun X => by rw [← act_mul,inv_mul_cancel,act_one])
  refine rank_le_of_kernel _ _ _ hi ?_
  intro X hX
  have he := (act_eq_iff ρ ρ h X).mpr (mem_kernel.mp hX)
  apply mem_kernel.mpr
  apply (act_eq_iff _ _ _ _).mp
  rw [← act_mul,inv_mul_cancel_right,act_mul,he]

end ZilberPink.Scott
