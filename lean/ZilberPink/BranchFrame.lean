import ZilberPink.CollisionBranch
import ZilberPink.EAInverse
import ZilberPink.FlagSlice
import ZilberPink.RealGroupOrbit

/-! # Orbit coordinates in a moving reference frame -/

namespace ZilberPink.Coordinates.BranchFrame

open Matrix Filter Set HodgeMinors.Relative
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r c d : ℕ} {B T S D : Mat r} (a : Fin r → ℤ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}

def raw (B T H : Mat r) := B⁻¹ * (T * H) * (T * B)⁻¹ * B

def normalize (B T H : Mat r) := LowerGauge.sliceCoordinates a 1 (raw B T H)

theorem raw_self (hB : B.det ≠ 0) (hT : T.det ≠ 0) : raw B T B = 1 := by
  have h : (T * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT hB
  rw [raw,mul_assoc B⁻¹,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),mul_one,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)]

theorem normalize_self (hB : B.det ≠ 0) (hT : T.det ≠ 0) : normalize a B T B = 1 := by
  rw [normalize,raw_self hB hT,LowerGauge.sliceCoordinates_self a (by simp)]

theorem normalize_transport (hD : D.det ≠ 0) (he : T * D = D * S) (B H : Mat r) :
    normalize a (D * B) T (D * H) = normalize a B S H := by
  have h (F : Mat r) : T * (D * F) = D * (S * F) := by rw [← mul_assoc,he,mul_assoc]
  simp only [normalize,raw,h,Matrix.mul_inv_rev,mul_assoc,nonsing_inv_mul_cancel_left D _ (isUnit_iff_ne_zero.mpr hD)]

theorem analytic_raw {B T H : E → Mat r} (hb : AnalyticAt ℂ B x) (ht : AnalyticAt ℂ T x)
    (hh : AnalyticAt ℂ H x) (hB : (B x).det ≠ 0) (hT : (T x).det ≠ 0) :
    AnalyticAt ℂ (fun y => raw (B y) (T y) (H y)) x := by
  have h : (T x * B x).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT hB
  exact analytic_mul (analytic_mul (analytic_mul ((analytic_inv_frame_at hB).comp hb) (analytic_mul ht hh))
    ((analytic_inv_frame_at h).comp_of_eq (analytic_mul ht hb) rfl)) hb

theorem analytic_normalize {B T H : E → Mat r} (hb : AnalyticAt ℂ B x) (ht : AnalyticAt ℂ T x)
    (hh : AnalyticAt ℂ H x) (hB : (B x).det ≠ 0) (hT : (T x).det ≠ 0) (he : H x = B x) :
    AnalyticAt ℂ (fun y => normalize a (B y) (T y) (H y)) x := by
  have h₀ : raw (B x) (T x) (H x) = 1 := by rw [he,raw_self hB hT]
  exact (LowerGauge.analytic_sliceCoordinates a (C := 1) (by simp)).comp_of_eq (analytic_raw hb ht hh hB hT) h₀

theorem near_normalize (hB : B.det ≠ 0) (hT : T.det ≠ 0) (he : ∀ p, T.mulVec '' step a B p = step a B p) :
    ∀ᶠ H in 𝓝 B, let R := normalize a B T H
      R.det ≠ 0 ∧ (∀ j k, a k ≤ a j → R j k = (1 : Mat r) j k) ∧
      ∀ p, step a (B * R) p = T.mulVec '' step a H p := by
  have h : (T * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT hB
  have ha : AnalyticAt ℂ (raw B T) B := analytic_raw analyticAt_const analyticAt_const analyticAt_id hB hT
  have ht : Tendsto (raw B T) (𝓝 B) (𝓝 1) := by rw [← raw_self hB hT];exact ha.continuousAt
  filter_upwards [ht.eventually (LowerGauge.eventually_sliceCoordinates a (C := 1) (by simp))] with H hH
  refine ⟨hH.1,hH.2.1,fun p => ?_⟩
  have hh := hH.2.2 p
  rw [one_mul] at hh
  have hc : step a B p = step a (T * B) p := (he p).symm.trans (columnSpace_mul _ _ _).symm
  calc
    _ = step a (B * raw B T H) p := step_mul_congr B hh
    _ = step a (T * H * (T * B)⁻¹ * B) p := by
      rw [raw,← mul_assoc B,← mul_assoc B,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB)]
    _ = step a (T * H * (T * B)⁻¹ * (T * B)) p := step_mul_congr _ hc
    _ = _ := by rw [mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),mul_one]; exact columnSpace_mul _ _ _

end
end ZilberPink.Coordinates.BranchFrame
