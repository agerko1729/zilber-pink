import ZilberPink.CuspTensorGram
import ZilberPink.CuspTensorReal
import ZilberPink.ABNTensor
import ZilberPink.MOTensor

/-! # Comparison of tensor metrics from comparison on the original fiber -/

namespace ZilberPink.Coordinates.Twist

open Matrix DiskMetric
open scoped ComplexOrder

variable {r : ℕ} (m k : ℕ) {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r}

theorem weil_rep (hB : Polarized w a Q B) :
    weilForm 0 (tag m k w a) (liftRep m k w Q) (rep m k w B) = rep m k w (weilForm w a Q B) := by
  unfold weilForm
  rw [map_liftRep,rep_mul,rep_transpose,rep_circle w a hB.basis Complex.I_ne_zero (by simp)]

theorem rep_congruent (w : ℤ) (S W : Mat r) :
    rep m k w (Sᴴ * W * S) = (rep m k w S)ᴴ * rep m k w W * rep m k w S := by
  rw [rep_mul,rep_mul]
  change rep m k w (S.map (starRingEnd ℂ)).transpose * _ * _ = ((rep m k w S).map (starRingEnd ℂ)).transpose * _ * _
  rw [rep_transpose,rep_conj]

theorem compare_sq (hB : Polarized w a Q B) (hC : Polarized w a Q C) {L : ℝ}
    (h : ∀ v : Vec r, star v = v → sq w a Q C v ≤ L * sq w a Q B v) (u : Vec (size r m k w)) :
    sq 0 (tag m k w a) (liftRep m k w Q) (rep m k w C) u ≤
      (2^(size r m k w) * (max 1 L)^(m*k)) * sq 0 (tag m k w a) (liftRep m k w Q) (rep m k w B) u := by
  obtain ⟨S,hS,hb⟩ := exists_orthonormal hB
  let W := Sᴴ * weilForm w a Q C * S
  have hW : W.PosDef := (weil_posDef hC).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hS))
  have hd (i) : (W i i).re ≤ max 1 L := by
    have hh := comparison_complex hB hC h (S.col i)
    rw [sq_column,sq_column,hb,one_apply_eq,Complex.one_re,mul_one] at hh
    exact hh.trans (le_max_right ..)
  have hT := isUnit_iff_ne_zero.mpr (rep_det m k w hS.ne_zero)
  have hC' := polarized m k hC (map_liftRep m k w (algebraMap ℚ ℂ) Q)
  refine compare_columns hC' hT ?_ ?_ u
  · rw [weil_rep _ _ hB,← rep_congruent,hb,rep_one]
  intro i
  rw [sq_column,weil_rep _ _ hC,← rep_congruent]
  exact Tensor.rho_diag_bound m k hW (le_max_left ..) hd (idx r m k w i)

end ZilberPink.Coordinates.Twist
