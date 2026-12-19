import ZilberPink.YWField
import ZilberPink.YXCompact

/-!
# Inclusion of differentiable competitors in the scalar relaxation
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric

open MeasureTheory Set
open scoped Matrix.Norms.Elementwise

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (M : FlatMetric X ρ)

noncomputable def logField : LogField X ρ where
  value p := logNorm (M.value p)
  homogeneous p := logNorm_homogeneous (M.pos p)
  deck a p v := by rw [M.equivariant, logNorm, logNorm, qForm_change]
  integrable D L v hv := by
    obtain ⟨Q, hQ⟩ := M.exists_chart L
    have h := Q.integrable hv
    rw [hQ.disk] at h
    refine h.congr (D.carried.mono fun z hz => ?_)
    exact congrArg (fun H => logNorm H v) (hQ.values z hz)

theorem bounded_logField {U : Set ℂ} (hi : IntegrableOn M.baseDensity U) :
    M.logField.Bounded U (M.total U) := by
  intro D L hD v hv
  obtain ⟨Q, hQ⟩ := M.exists_chart L
  let g := fun z => logNorm (Q.H z) v
  have hs : ∀ z ∈ D.region, ContDiffAt ℝ 1 g z := by
    rw [← hQ.disk]
    exact fun z hz => logNorm_smooth (Q.smooth z hz) (Q.pos z hz) hv
  have hm : (∫ z in D.region, ‖fderiv ℝ g z‖ ^ 2) ≤ Q.energy := by
    rw [← hQ.disk]
    have hg : ContinuousOn (density Q.H) Q.disk.region :=
      fun z hz => (density_continuous (Q.pos z hz) (Q.smooth z hz)).continuousWithinAt
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (hg.integrableOn_compact Q.disk.compact) ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    have hb := logNorm_gradient ((Q.smooth z hz).differentiableAt one_ne_zero) (Q.pos z hz) hv
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt (density_nonneg (Q.pos z hz)))
  rw [hQ.energy] at hm
  refine ⟨M.logField.integrable D L v hv, fun ε hε => ⟨g, Or.inl hs, ?_, ?_⟩⟩
  · refine le_trans ?_ hε.le
    apply le_of_eq
    refine integral_eq_zero_of_ae (D.carried.mono fun z hz => ?_)
    change |logNorm (M.value (L.lift z)) v - logNorm (Q.H z) v| = 0
    rw [hQ.values z hz, sub_self, abs_zero]
  exact (Real.sqrt_le_sqrt (hm.trans (M.total_mono hi hD))).trans (le_add_of_nonneg_right hε.le)

end ZilberPink.Energy.Hermitian.FlatMetric
