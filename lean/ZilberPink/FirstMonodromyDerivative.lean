import ZilberPink.FirstMonodromyTransfer
import ZilberPink.FirstMonodromyMixed

/-! The analytic parameter derivative along a fixed path satisfies the
prolonged system obtained by linearizing the connection. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Set Matrix
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {D : Set ℂ} {x y : D} {γ : Path x y} {A : ℂ × ℂ → Mat r} {a : ℂ}
    {W : I → ℂ → Mat r}

theorem Branches.firstJet (h : Branches A a γ W) (ha : ∀ z ∈ D, AnalyticAt ℂ A (a,z))
    (h₀ : AnalyticAt ℂ (W 0) a) (hd : (W 0 a).det ≠ 0) :
    Along (JetAt (fun z => A (a,z)) (parameterDerivative A a)) γ (fun s => (W s a,deriv (W s) a)) := by
  have hm : AnalyticOnNhd ℂ (fun z => A (a,z)) D := fun z hz =>
    (ha z hz).comp (analyticAt_const.prod analyticAt_id)
  intro s
  let z := (γ s).val
  obtain ⟨U,hu,hU,he⟩ := h.transfer s (ha z (γ s).property)
  have hw := h.analytic (fun t => ha _ (γ t).property) h₀ s
  have hn : (W s a).det ≠ 0 := h.self_of_nhds.linear_det hm hd s
  let H := fun p : ℂ × ℂ => U p * W s p.1
  have hh : AnalyticAt ℂ H (a,z) := hu.fun_mul (hw.comp_of_eq analyticAt_fst rfl)
  have hc : ContinuousAt (fun p : ℂ × ℂ => (W s p.1).det) (a,z) :=
    continuous_id.matrix_det.continuousAt.comp (hw.continuousAt.comp_of_eq continuousAt_fst rfl)
  have hH : ∀ᶠ p in 𝓝 (a,z), Fundamental (fun t => A (p.1,t)) (fun t => H (p.1,t)) p.2 := by
    filter_upwards [hU,hc.eventually_ne hn] with p hp hp'
    refine ⟨?_,(hp.2.mul_const (W s p.1)).congr_deriv (mul_assoc _ _ _)⟩
    unfold H
    rw [det_mul]
    exact mul_ne_zero hp.1 hp'
  refine ⟨(fun t => (H (a,t),parameterDerivative H a t)),?_,?_⟩
  · have ht : ContinuousAt (fun t => (a,t)) z := continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht.eventually (ha z (γ s).property).eventually_analyticAt,ht.eventually hh.eventually_analyticAt,
      ht.eventually (eventually_eventually_nhds.mpr hH)] with t ht₁ ht₂ ht₃
    exact family_jet ht₁ ht₂ ht₃
  have hg : Continuous (fun t : I => (a,(γ t).val)) := continuous_const.prodMk (continuous_subtype_val.comp γ.continuous)
  filter_upwards [he,hg.continuousAt.eventually hh.eventually_analyticAt] with t ht hu
  exact Prod.ext ht.self_of_nhds ((parameter_deriv hu).congr_of_eventuallyEq ht).deriv

end
end ZilberPink.Fuchsian.Infinitesimal
