import ZilberPink.KummerMass
import ZilberPink.DiskMomentsCutoff

/-!
# Averages over complex embeddings in arbitrary data fields
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Separation
open scoped NumberField
variable {K F : CoeffField} [NumberField K] [NumberField F]

def avg (w : (K →+* ℂ) → ℝ) : ℝ := (∑ σ, w σ) / (Nat.card (K →+* ℂ) : ℝ)

theorem card_pos (K : CoeffField) [NumberField K] : (0:ℝ) < Nat.card (K →+* ℂ) := by
  rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card]
  exact Nat.cast_pos.mpr Module.finrank_pos

theorem avg_comp (φ : K →+* F) (w : (K →+* ℂ) → ℝ) :
    avg (fun σ : F →+* ℂ => w (σ.comp φ)) = avg w := by
  letI : Algebra K F := φ.toAlgebra
  have h := LineApprox.prod_restrict (F:=F) (fun σ : K →+* ℂ => Real.exp (w σ))
  change (∏ σ : F →+* ℂ, Real.exp (w (σ.comp φ))) = _ at h
  rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_nat_mul] at h
  have he := Real.exp_injective h
  unfold avg
  rw [he,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,NumberField.Embeddings.card,NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ K F,Nat.cast_mul,mul_comm (Module.finrank ℚ K:ℝ)]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R:=K) (M:=F)).ne')

theorem avg_le_mass {w : (K →+* ℂ) → ℝ} {P : Set (K →+* ℂ)}
    (hb : ∀ σ, w σ ≤ 1) (hs : ∀ σ, w σ ≠ 0 → σ ∈ P) : avg w ≤ LineApprox.mass P := by
  classical
  refine div_le_div_of_nonneg_right ?_ (card_pos K).le
  calc
    _ ≤ ∑ σ : K →+* ℂ, if σ ∈ P then (1:ℝ) else 0 := by
      refine Finset.sum_le_sum fun σ _ => ?_
      split_ifs with h
      · exact hb σ
      exact le_of_eq (not_not.mp (mt (hs σ) h))
    _ = _ := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      congr 1
      rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
      rfl

theorem exists_of_pos_avg {w : (K →+* ℂ) → ℝ} (h : 0 < avg w) : ∃ σ, w σ ≠ 0 := by
  by_contra! hn
  simp [avg,hn] at h

end
end ZilberPink.Precision.DiskMoments
