import ZilberPink.LinearDetector
import ZilberPink.DetectorAnalytic
import ZilberPink.EARank

/-!
# Differential tests at the identity of a rational group

Use the line detector modulo its own line. The kernel of
the differential consists of Lie directions.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Module
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {G : Set (Mat r)}

theorem exists_identity_equations (hG : RationalGroup G) :
    ∃ (m : ℕ) (f : Mat r → Vec m), AnalyticAt ℂ f 1 ∧ (∀ T ∈ G, f T = 0) ∧
      (fderiv ℂ f 1).ker ≤ lieSpace hG := by
  obtain ⟨D⟩ := Tensor.exists_lineDetector hG
  let Y := Tensor.Word r D.m D.k → ℂ
  let v : Mat r → Y := fun T => (Tensor.rho D.m D.k T).mulVec D.v
  let e := (finBasis ℂ (Mat r)).equivFun.toContinuousLinearEquiv
  have ha : AnalyticAt ℂ v 1 := by
    have h (i j : Fin r) : AnalyticAt ℂ (fun t => e.symm t i j) (e 1) :=
      analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (e.symm.analyticAt _) i) j
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℂ (fun T : Mat r => ∑ j, Tensor.rho D.m D.k T i j * D.v j) 1
    refine Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_mul ?_ analyticAt_const
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      (Tensor.rho_analyticAt D.m D.k h i j).comp (e.analyticAt 1)
  let U := Submodule.span ℂ {D.v}
  let b := (finBasis ℂ (Y ⧸ U)).equivFun
  let L := LinearMap.toContinuousLinearMap (b.toLinearMap.comp U.mkQ)
  have hL (u : Y) : L u = 0 ↔ ∃ c : ℂ, c • D.v = u := by
    change b (U.mkQ u) = 0 ↔ _
    rw [b.map_eq_zero_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton
  refine ⟨_, L ∘ v, (L.analyticAt _).comp ha, ?_, ?_⟩
  · intro T hT
    obtain ⟨_, c, _, hc⟩ := (D.detects T).mp hT
    exact (hL _).mpr ⟨c, hc.symm⟩
  intro X hX
  have hv : L (fderiv ℂ v 1 X) = 0 :=
    (DFunLike.congr_fun (L.hasFDerivAt.comp 1 ha.differentiableAt.hasFDerivAt).fderiv X).symm.trans hX
  obtain ⟨c, hc⟩ := (hL _).mp hv
  have hd : HasDerivAt (expFlow X) X 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => expFlow_deriv X i j
  have h : HasDerivAt (v ∘ expFlow X) (fderiv ℂ v 1 X) 0 :=
    (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hd (expFlow_zero X).symm
  rw [← hc] at h
  exact (D.mem_lieSpace_iff hG X).mpr ⟨c, hasDerivAt_pi.mp h⟩

end ZilberPink.Coordinates.RationalGroup
