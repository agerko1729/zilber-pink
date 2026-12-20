import ZilberPink.Filtered

/-!
# The dimension of a sum modulo a filtration step

Subtracting the rank of the intersection accounts for directions
already present in both summands. No splitting is required.
-/

namespace ZilberPink.Filtered

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem rank_submodular (F U V : Submodule K E) :
    rank F (U ⊔ V) + rank F (U ⊓ V) ≤ rank F U + rank F V := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq U V
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ F) (V ⊓ F)
  have h₃ : (U ⊓ F) ⊔ (V ⊓ F) ≤ (U ⊔ V) ⊓ F :=
    sup_le (inf_le_inf_right F le_sup_left) (inf_le_inf_right F le_sup_right)
  have h₄ := Submodule.finrank_mono h₃
  rw [inf_inf_inf_comm, inf_idem] at h₂
  unfold rank
  omega

theorem rank_sup_le (F U V : Submodule K E) :
    rank F (U ⊔ V) ≤ rank F U + rank F V := by
  have h := rank_submodular F U V
  have hn := rank_nonneg F (U ⊓ V)
  omega

theorem rank_sup_sub_eq (F U V : Submodule K E) :
    rank F (U ⊔ V) - rank F U = rank (U ⊔ F) V := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (U ⊔ V) F
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq U F
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq V (U ⊔ F)
  rw [sup_comm U V, sup_assoc] at h₁
  rw [sup_comm V U] at h₁
  unfold rank
  omega

theorem rank_sup_sub_le (F C : Submodule K E) {H U V : Submodule K E}
    (hh : H ≤ U) (hu : U ≤ V) :
    rank F (H ⊔ (V ⊓ C)) - rank F U ≤ rank F (V ⊓ C) - rank F (U ⊓ C) := by
  have hm := rank_mono F (sup_le_sup_right hh (V ⊓ C))
  have h := rank_submodular F U (V ⊓ C)
  rw [← inf_assoc, inf_eq_left.mpr hu] at h
  omega

end ZilberPink.Filtered
