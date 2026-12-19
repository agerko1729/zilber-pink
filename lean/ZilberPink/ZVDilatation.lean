import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Distortion of planar linear maps

The same dilatation bounds both directions. Close to
the identity a linear error bounds the dilatation.
-/

namespace ZilberPink.Energy.Dilatation

open Complex

noncomputable section

variable {L M : ℂ →L[ℝ] ℂ} {K δ : ℝ}

def wedge (z w : ℂ) : ℝ := z.re*w.im-z.im*w.re

theorem det_eq (L : ℂ →L[ℝ] ℂ) : L.det = wedge (L 1) (L I) := by
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr,wedge,mul_comm]

private theorem axes (L : ℂ →L[ℝ] ℂ) (z : ℂ) : L z = (z.re:ℂ) * L 1 + (z.im:ℂ) * L I := by
  have he : z.re • (1:ℂ) + z.im • I = z := by simpa only [real_smul,mul_one] using re_add_im z
  conv_lhs => rw [← he,map_add,map_smul,map_smul,real_smul,real_smul]

theorem wedge_map (L : ℂ →L[ℝ] ℂ) (z w : ℂ) : wedge (L z) (L w) = L.det * wedge z w := by
  rw [det_eq,axes L z,axes L w]
  simp only [wedge,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring

private theorem wedge_bound (z w : ℂ) : |wedge z w| ≤ ‖z‖*‖w‖ := by
  have he : wedge z w = (star z * w).im := by simp [wedge,mul_im,sub_eq_add_neg]
  rw [he,← norm_star z,← norm_mul]
  exact abs_im_le_norm _

private theorem norm_lower (L : ℂ →L[ℝ] ℂ) (z : ℂ) : |L.det| * ‖z‖ ≤ ‖L‖*‖L z‖ := by
  by_cases h : z = 0
  · simp [h]
  have he : wedge z (I*z) = ‖z‖^2 := by simp [wedge,Complex.sq_norm,Complex.normSq_apply]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  calc
    _ = |wedge (L z) (L (I*z))| := by rw [wedge_map,he,abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]; ring
    _ ≤ ‖L z‖ * ‖L (I*z)‖ := wedge_bound _ _
    _ ≤ ‖L z‖ * (‖L‖*‖I*z‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [norm_mul,norm_I,one_mul]; ring

theorem inverse (hm : L.comp M = ContinuousLinearMap.id ℝ ℂ) (h : ‖L‖^2 ≤ K*|L.det|) :
    ‖M‖^2 ≤ K*|M.det| := by
  have he (z : ℂ) : L (M z) = z := DFunLike.congr_fun hm z
  have hd : |L.det| * |M.det| = 1 := by
    rw [← abs_mul,det_eq M,← wedge_map,he,he]
    simp [wedge]
  have hp : 0 < |L.det| := lt_of_le_of_ne (abs_nonneg _) fun he => by simp [← he] at hd
  have hb : ‖M‖ ≤ ‖L‖/|L.det| := by
    refine M.opNorm_le_bound (div_nonneg (norm_nonneg _) hp.le) fun z => ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm ‖M z‖]
    simpa only [he] using norm_lower L (M z)
  calc
    _ ≤ (‖L‖/|L.det|)^2 := pow_le_pow_left₀ (norm_nonneg _) hb _
    _ ≤ K*|M.det| := by
      rw [div_pow,div_le_iff₀ (sq_pos_of_pos hp)]
      convert h using 1
      rw [show K*|M.det| * |L.det|^2 = K*|L.det| *(|L.det| * |M.det|) by ring,hd,mul_one]

theorem near_identity (h : ‖L-ContinuousLinearMap.id ℝ ℂ‖ ≤ δ) (hb : δ ≤ 1/4) :
    ‖L‖^2 ≤ (1+9*δ)*|L.det| := by
  have hn := (norm_nonneg _).trans h
  have hu (z : ℂ) (hz : ‖z‖ = 1) : ‖L z-z‖ ≤ δ := by
    have ht := (L-ContinuousLinearMap.id ℝ ℂ).le_opNorm z
    rw [hz,mul_one] at ht
    exact ht.trans h
  have hv (z : ℂ) (hz : ‖z‖ = 1) : |(L z).re-z.re| ≤ δ ∧ |(L z).im-z.im| ≤ δ :=
    ⟨(abs_re_le_norm (L z-z)).trans (hu z hz),(abs_im_le_norm (L z-z)).trans (hu z hz)⟩
  obtain ⟨h₁,h₂⟩ := hv 1 norm_one
  obtain ⟨h₃,h₄⟩ := hv I norm_I
  simp only [one_re,one_im,I_re,I_im,sub_zero] at h₁ h₂ h₃ h₄
  have hdet : 1-2*δ ≤ L.det := by
    have ha : 1-δ ≤ (L 1).re := by linarith [(abs_le.mp h₁).1]
    have hd : 1-δ ≤ (L I).im := by linarith [(abs_le.mp h₄).1]
    have ht := mul_le_mul ha hd (by linarith) (by linarith)
    have hs := mul_le_mul h₂ h₃ (abs_nonneg _) hn
    rw [← abs_mul] at hs
    rw [det_eq,wedge]
    linarith [le_abs_self ((L 1).im*(L I).re)]
  have hnorm : ‖L‖ ≤ 1+δ := by
    have hi := norm_sub_norm_le L (ContinuousLinearMap.id ℝ ℂ)
    rw [ContinuousLinearMap.norm_id] at hi
    linarith
  calc
    _ ≤ (1+δ)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ ≤ (1+9*δ)*(1-2*δ) := by nlinarith only [hn,mul_nonneg hn (sub_nonneg.mpr hb)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdet.trans (le_abs_self _)) (by linarith)

end
end ZilberPink.Energy.Dilatation
