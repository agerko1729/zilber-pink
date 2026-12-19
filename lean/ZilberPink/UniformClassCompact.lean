import ZilberPink.ADAEstimates

/-! # Uniform inversion for bounded matrices of fixed nonzero determinant -/

namespace ZilberPink.Coordinates.UniformClass

open Set Matrix
open scoped Matrix.Norms.Elementwise
variable {r : ℕ}

theorem inversion (d : ℂ) (C K : ℝ) :
    ∃ L : ℝ, ∀ A : Mat r, A.det = d → d ≠ 0 → ‖A‖ ≤ C → ∀ v : Vec r, ‖A.mulVec v‖ ≤ K → ‖v‖ ≤ L := by
  let S := Metric.closedBall (0 : Mat r) C ×ˢ Metric.closedBall (0 : Vec r) K
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have he : Continuous (fun x : Mat r × Vec r => d⁻¹ • x.1.adjugate.mulVec x.2) :=
    continuous_const.smul (continuous_fst.matrix_adjugate.matrix_mulVec continuous_snd)
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn he.continuousOn
  refine ⟨L,fun A hA hd hc v hv => ?_⟩
  have hh := hL (A,A.mulVec v) ⟨mem_closedBall_zero_iff.mpr hc,mem_closedBall_zero_iff.mpr hv⟩
  simpa only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,hA,smul_smul,inv_mul_cancel₀ hd,one_smul] using hh

theorem apply_bound (C K : ℝ) :
    ∃ L : ℝ, ∀ A : Mat r, ‖A‖ ≤ C → ∀ v : Vec r, ‖v‖ ≤ K → ‖A.mulVec v‖ ≤ L := by
  let S := Metric.closedBall (0 : Mat r) C ×ˢ Metric.closedBall (0 : Vec r) K
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have he : Continuous (fun x : Mat r × Vec r => x.1.mulVec x.2) := continuous_fst.matrix_mulVec continuous_snd
  obtain ⟨L,hL⟩ := hs.exists_bound_of_continuousOn he.continuousOn
  exact ⟨L,fun A hA v hv => hL (A,v) ⟨mem_closedBall_zero_iff.mpr hA,mem_closedBall_zero_iff.mpr hv⟩⟩

end ZilberPink.Coordinates.UniformClass
