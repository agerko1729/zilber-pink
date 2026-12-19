import ZilberPink.WallPlotBoundary
import ZilberPink.WallPlotSource

/-! # Punctured product charts with analytic recovery of every ambient plot -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n k : ℕ} {M : ProjectiveModel X n} {U : Set X}

theorem SingleBoundary.parameter (h : M.SingleBoundary U) {f : Vec k → X} (hf : M.Plot f)
    (hx : f 0 ∉ U) :
    ∃ (d : ℕ) (P : ℂ × Vec d → X) (q : Vec k → ℂ × Vec d),
      AnalyticAt ℂ q 0 ∧ q 0 = 0 ∧ P ∘ q =ᶠ[𝓝 0] f ∧
      ∀ y, ‖y‖ < 1 → M.AnalyticSource P y ∧ (P y ∈ U ↔ y.1 ≠ 0) := by
  obtain ⟨d,A,i,hA⟩ := h _ hx
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (A.plot.eventually_plot.and hA)
  let c : ℂ := ε
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let p := fun (x : ℂ × Vec d) (j : Fin d) => c * (if j = i then x.1 else x.2 j)
  have hp (x : ℂ × Vec d) : AnalyticAt ℂ p x := by
    refine analyticAt_pi_iff.mpr fun j => ?_
    by_cases he : j = i
    · simp only [if_pos he]
      exact analyticAt_const.fun_mul analyticAt_fst
    simp only [if_neg he]
    exact analyticAt_const.fun_mul (analyticAt_pi_iff.mp analyticAt_snd j)
  have hp' (x : ℂ × Vec d) (hx : ‖x‖ < 1) : p x ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff,pi_norm_lt_iff hε]
    intro j
    have hn : ‖(if j = i then x.1 else x.2 j)‖ < 1 := by
      split
      · exact (max_lt_iff.mp hx).1
      exact (norm_le_pi_norm _ _).trans_lt (max_lt_iff.mp hx).2
    unfold p c
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    simpa using mul_lt_mul_of_pos_left hn hε
  let v := A.q ∘ M.chart A.j ∘ f
  have hv : AnalyticAt ℂ v 0 := A.germAnalytic_parameters.plot hf
  have hv₀ : v 0 = 0 := A.origin
  let q := fun t => (c⁻¹ * v t i,c⁻¹ • v t)
  have hq : AnalyticAt ℂ q 0 :=
    (analyticAt_const.fun_mul (analyticAt_pi_iff.mp hv i)).prod ((show AnalyticAt ℂ (fun _ : Vec k => c⁻¹) 0 from analyticAt_const).smul hv)
  have he (t) : p (q t) = v t := by
    funext j
    by_cases h : j = i <;> simp [p,q,h,hc]
  refine ⟨d,A.g ∘ p,q,hq,by simp [q,hv₀],?_,?_⟩
  · filter_upwards [hf.eventually_of_near A.recovers] with t ht
    exact (congrArg A.g (he t)).trans (ht (mem_univ _)).2
  intro y hy
  obtain ⟨hg,hu⟩ := hb (hp' y hy)
  refine ⟨?_,?_⟩
  · intro b t ht ht₀
    have hc : (p ∘ t) 0 = p y := congrArg p ht₀
    exact (hc.symm ▸ hg).comp_at ((hp y).comp_of_eq ht ht₀)
  simpa [p,hc] using hu

end ZilberPink.Coordinates.ProjectiveModel
