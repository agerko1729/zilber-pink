import ZilberPink.PlaneVariationFlag
import ZilberPink.PlaneFlagFrame

/-! A global frame in which the Hodge filtration is the constant coordinate flag. -/

namespace ZilberPink.Coordinates.PlaneVariation.Global

open Matrix HodgeMinors PlaneFlag PlaneBundle
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf)

theorem localFrames : LocalFrames V.label P F.H :=
  ⟨fun z _ => F.H_det z,F.analytic_flag,F.meromorphic_flag⟩

private theorem mero_evaluate (D : PolMat d) (i j : Fin d) :
    MeromorphicAt (fun t : ℂ => evaluate D t⁻¹ i j) 0 := by
  change MeromorphicAt (fun t : ℂ => (D i j).eval t⁻¹) 0
  simp_rw [Polynomial.eval_eq_sum_range]
  exact MeromorphicAt.fun_sum fun k _ =>
    (MeromorphicAt.const _ _).mul (analyticAt_id.meromorphicAt.inv.pow k)

def reframe (D : PolMat d) (hd : ∀ t, (evaluate D t).det ≠ 0) : Global V hf where
  F z := F.F z * evaluate D z
  basis z := by rw [det_mul]; exact mul_ne_zero (F.basis z) (hd z)
  analytic i z hz := by
    simp_rw [← mul_assoc]
    exact analytic_matrix_mul (F.analytic i z hz) (analytic_evaluate D z)
  mero i j := by
    simp_rw [← mul_assoc]
    exact mero_mul F.mero (mero_evaluate D) i j
  mero_inv i j := by
    simp_rw [Matrix.mul_inv_rev,mul_assoc]
    exact mero_mul (mero_inv (mero_evaluate D)) F.mero_inv i j

def Adapted : Prop := ∀ z ∉ P, ∀ p, step V.label (F.H z) p = step V.label 1 p

theorem exists_adapted (F : Global V hf) : ∃ G : Global V hf, G.Adapted := by
  obtain ⟨D,hd,hf'⟩ := F.localFrames.exists_frame
  refine ⟨F.reframe D hd,fun z hz p => ?_⟩
  have h : (F.reframe D hd).H z = (evaluate D z)⁻¹ * F.H z := by
    change (F.F z * evaluate D z)⁻¹ * _ = _
    rw [Matrix.mul_inv_rev,mul_assoc]
    rfl
  have hs (B C : Mat d) : step V.label (B*C) p = B.mulVec '' step V.label C p := columnSpace_mul ..
  rw [h,hs,← hf' z hz p,← hs,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd z))]

end
end ZilberPink.Coordinates.PlaneVariation.Global
