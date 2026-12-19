import ZilberPink.YGTesting
import ZilberPink.YGArea
import ZilberPink.YDDirectional

/-!
# Integration of a compactly supported derivative on a planar covering
-/

namespace ZilberPink.RiemannCover

open Function Set Filter MeasureTheory Energy
open scoped Topology ContDiff
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (A : PlaneAtlas Ω) (v : ℂ)

def coordinate : Ω → ℝ := (InnerProductSpace.toDual ℝ ℂ v) ∘ A.proj

theorem grad_coordinate (x : Ω) : A.grad (coordinate A v) x = v := by
  rw [PlaneAtlas.grad,coordinate,PlaneAtlas.diff_proj,ContinuousLinearMap.fderiv]
  exact (InnerProductSpace.toDual ℝ ℂ).symm_apply_apply _

private theorem integral_direction {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ x, fderiv ℝ q x v) = 0 := by
  have hl := (hq.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn (s := univ)
  have h := Weak.directional_parts isOpen_univ hc (subset_univ _) (u := fun _ => (1:ℝ))
    (LipschitzWith.const (1:ℝ)).locallyLipschitz.locallyLipschitzOn hl Subset.rfl v
  have he : (∫ x in tsupport q, fderiv ℝ q x v) = ∫ x, fderiv ℝ q x v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
  simp only [Weak.partialDeriv,fderiv_const_apply,ContinuousLinearMap.zero_apply,zero_mul,integral_zero,mul_one,he] at h
  exact neg_eq_zero.mp h.symm

variable [MeasurableSpace Ω] [BorelSpace Ω]

omit [BorelSpace Ω] in
theorem coordinate_laplacian : A.Laplacian (coordinate A v) 0 := by
  intro i
  let T := A.chart i
  let g := coordinate A v ∘ T.lift
  have he (z : ℂ) (hz : z ∈ T.domain) : gradient g z = v := by
    have h := A.grad_eq T (T.mem hz) (q := coordinate A v)
    rw [T.proj z hz,grad_coordinate] at h
    exact h.symm
  rw [show A.localMeasure 0 i = 0 by simp [PlaneAtlas.localMeasure]]
  refine ⟨by simp,Weak.measurable_gradient _,?_,?_⟩
  · intro K hc hk
    exact (integrableOn_const hc.measure_ne_top (C := v)).congr_fun
      (fun z hz => (he z (hk hz)).symm) hc.isClosed.measurableSet
  intro q hq hc ht
  have hh (z : ℂ) : fderiv ℝ q z (gradient g z) = fderiv ℝ q z v := by
    by_cases hz : z ∈ tsupport q
    · rw [he z (ht hz)]
    simp only [fderiv_of_notMem_tsupport ℝ hz,ContinuousLinearMap.zero_apply]
  change (∫ x, q x ∂(0 : Measure ℂ)) = -(∫ x, fderiv ℝ q x (gradient g x))
  simp only [integral_zero_measure,hh,integral_direction v hq hc,neg_zero]

theorem integral_diff [T2Space Ω] {q : Ω → ℝ} (hq : A.Smooth q) (hc : HasCompactSupport q) :
    (∫ x, A.diff q x v ∂A.area) = 0 := by
  have h := ((coordinate_laplacian A v).testing A.euclidean_area hq.regular hc).parts
  simp only [grad_coordinate,integral_zero_measure] at h
  exact neg_eq_zero.mp h.symm

end
end ZilberPink.RiemannCover
