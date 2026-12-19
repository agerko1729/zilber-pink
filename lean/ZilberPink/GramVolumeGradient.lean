import ZilberPink.GramVolumeJacobi
import ZilberPink.GramVolumeTrace
import ZilberPink.YHDensity

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix MeasureTheory Energy.Hermitian
open Energy.Dirichlet (cartanSq_anti unitdet)
open scoped MatrixOrder ComplexOrder Matrix.Norms.Elementwise
variable {r : ℕ} {H : ℂ → Mat r} {z : ℂ} {A : Mat r}

/-- Adding a fixed positive semidefinite matrix to the field
decreases the pointwise energy. -/
theorem gradient (hf : ContDiffAt ℝ 1 H z) (h : (H z).PosDef) (hk : A.PosSemidef) :
    ContDiffAt ℝ 1 (fun y => logdet (H y+A)) z ∧
      ‖fderiv ℝ (fun y => logdet (H y+A)) z‖ ≤ Real.sqrt (r*density H z) := by
  have ha := h.add_posSemidef hk
  have hl := smooth_logdet (unitdet ha)
  have ha' : ContDiffAt ℝ 1 (fun y => H y+A) z := hf.add contDiffAt_const
  have hc := hl.comp z ha'
  refine ⟨hc,?_⟩
  have hd := ((hl.differentiableAt one_ne_zero).hasFDerivAt.comp z
    ((hf.differentiableAt one_ne_zero).hasFDerivAt.add_const A)).fderiv
  have ht (v : ℂ) (hv : cartanSq (H z) (fderiv ℝ H z v) ≤ density H z) :
      |fderiv ℝ (fun y => logdet (H y+A)) z v| ≤ Real.sqrt (r*density H z)/2 := by
    change |fderiv ℝ (logdet ∘ (fun y => H y+A)) z v| ≤ _
    have he := (DFunLike.congr_fun hd v).trans (derivative_logdet (unitdet ha) (fderiv ℝ H z v))
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := cartanSq_anti h ha (le_add_of_nonneg_right hk.nonneg) (fderiv ℝ H z v)
    exact div_le_div_of_nonneg_right ((trace_bound ha _).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hh.trans hv) (Nat.cast_nonneg r)))) (by norm_num)
  have h₁ := ht 1 (le_add_of_nonneg_right (cartanSq_nonneg h _))
  have h₂ := ht Complex.I (le_add_of_nonneg_left (cartanSq_nonneg h _))
  exact (norm_le_axes _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

theorem dispersion (P : Chart r) (hA : A.PosSemidef) :
    let f := fun z => logdet (P.H z + A)
    Integrable f P.disk.prob ∧
      (∫ z, |f z - (∫ y, f y ∂P.disk.prob)| ∂P.disk.prob) ≤ 8*Real.sqrt (r*P.energy) := by
  have hd (z) (hz : z ∈ P.disk.region) := gradient (P.smooth z hz) (P.pos z hz) hA
  refine ⟨P.disk.integrable fun z hz => (hd z hz).1.continuousAt.continuousWithinAt,?_⟩
  have h := P.disk.poincare_of_bound (fun z hz => (hd z hz).1.differentiableAt one_ne_zero)
    (fun z hz => (continuousAt_const.mul (density_continuous (P.pos z hz) (P.smooth z hz))).sqrt.continuousWithinAt)
    (fun z hz => (hd z hz).2)
  have he : (∫ z in P.disk.region, Real.sqrt (r*density P.H z)^2) = r*P.energy := by
    refine (setIntegral_congr_fun P.disk.measurable fun z hz =>
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg r) (density_nonneg (P.pos z hz)))).trans ?_
    rw [integral_const_mul]
    rfl
  simpa only [Pi.mul_apply,he] using h

end
end ZilberPink.GramVolume
