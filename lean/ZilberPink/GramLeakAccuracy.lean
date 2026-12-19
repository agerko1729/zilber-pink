import ZilberPink.GramLeakBound
import ZilberPink.CauchyGateConvergence

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open CauchyGate FrameTaylor Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

def permFrame (d : ℕ) (e : Equiv.Perm I) : Frame (Modes I d ⊕ Modes I d) where
  val := ideal d e
  inv := ideal d e⁻¹
  val_inv := by simp [ideal,fromBlocks_multiply,← map_mul]
  inv_val := by simp [ideal,fromBlocks_multiply,← map_mul]

/-- The two-way discrepancy from the ideal image of an arbitrary
Euclidean state, in terms of its condition number. -/
theorem discrepancy {t C : ℝ} {T : Matrix I I ℂ} (P X : Frame I)
    (hf : Approx t C P.val T) (hr : Approx t C (P⁻¹).val T⁻¹) :
    let Y := P*X
    let R := ‖(X⁻¹).val‖ * ‖X.val‖ * ((C-1)*t)
    positive (relative T X Y) ≤ Fintype.card I * R ∧
    positive (relative T⁻¹ Y X) ≤ Fintype.card I * R := by
  have h₁ : relative P.val X (P*X) = 1 := by
    rw [relative,mul_assoc,← Units.val_mul,Units.inv_mul]
  have h₂ : relative (P⁻¹).val (P*X) X = 1 := by
    rw [relative,← Units.val_mul,← _root_.mul_inv_rev,Units.inv_mul]
  have hn : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
    simpa using (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm I))
  have hu : ‖((P*X)⁻¹).val‖ ≤ ‖(X⁻¹).val‖ := by
    rw [_root_.mul_inv_rev,Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hr.norm_le)
  have hv : ‖(P*X).val‖ ≤ ‖X.val‖ := by
    rw [Units.val_mul]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hf.norm_le)
  have he : 0 ≤ (C-1)*t := mul_nonneg (sub_nonneg.mpr hf.one_le) hf.nonneg
  constructor
  · refine (near_isometry (X := X) (Y := P*X) hf.error (by rw [h₁];exact hn)).1.trans ?_
    gcongr
  · refine (near_isometry (X := P*X) (Y := X) hr.error (by rw [h₂];exact hn)).1.trans ?_
    gcongr

theorem band_error {d : ℕ} {C r : ℝ} {T : Matrix I I ℂ} (P X : Frame I)
    (hf : Approx ((1/2:ℝ)^d) C P.val T) (hr : Approx ((1/2:ℝ)^d) C (P⁻¹).val T⁻¹)
    (hX : ‖(X⁻¹).val‖ * ‖X.val‖ ≤ r^d) :
    let Y := P*X
    let R := (C-1)*(r/2)^d
    positive (relative T X Y) ≤ Fintype.card I * R ∧
    positive (relative T⁻¹ Y X) ≤ Fintype.card I * R := by
  obtain ⟨h₁,h₂⟩ := discrepancy P X hf hr
  have hb : ‖(X⁻¹).val‖ * ‖X.val‖ * ((C-1)*(1/2:ℝ)^d) ≤ (C-1)*(r/2)^d := by
    refine (mul_le_mul_of_nonneg_right hX (mul_nonneg (sub_nonneg.mpr hf.one_le) (by positivity))).trans_eq ?_
    rw [show r/2 = r * (1/2) by ring,mul_pow]
    ring
  have hu := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  exact ⟨h₁.trans hu,h₂.trans hu⟩

end
end ZilberPink.GramLeak
