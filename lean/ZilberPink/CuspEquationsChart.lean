import ZilberPink.CuspEquationsCrossing
import ZilberPink.JointCuspDivisor

/-! # Normal-crossing charts on a unit polydisk with plot recovery -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter JointCusp
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {U : Set X} {x : X}

structure CuspChart (M : ProjectiveModel X n) (U : Set X) (x : X) where
  k : ℕ
  d : ℕ
  positive : 0 < k
  g : Vec k × Vec d → X
  center : g 0 = x
  source : ∀ y, ‖y‖ < 1 → M.AnalyticSource g y ∧ (g y ∈ U ↔ divisor y ≠ 0)
  recover : ∀ {e : ℕ} {f : Vec e → X}, M.Plot f → f 0 = x → ∃ q : Vec e → Vec k × Vec d,
    AnalyticAt ℂ q 0 ∧ q 0 = 0 ∧ g ∘ q =ᶠ[𝓝 0] f

theorem ExactCrossing.chart (h : M.ExactCrossing U) (hx : x ∉ U) : Nonempty (M.CuspChart U x) := by
  obtain ⟨k,d,A,hk,hA⟩ := h _ hx
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (A.plot.eventually_plot.and hA)
  let c : ℂ := ε
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let p := fun (y : Vec k × Vec d) => c • Fin.append y.1 y.2
  have hp (y : Vec k × Vec d) : AnalyticAt ℂ p y := by
    refine analyticAt_pi_iff.mpr fun j => ?_
    induction j using Fin.addCases
    · simp only [Pi.smul_apply,smul_eq_mul,Fin.append_left]
      exact analyticAt_const.fun_mul (analyticAt_pi_iff.mp analyticAt_fst _)
    simp only [Pi.smul_apply,smul_eq_mul,Fin.append_right]
    exact analyticAt_const.fun_mul (analyticAt_pi_iff.mp analyticAt_snd _)
  have hp' (y : Vec k × Vec d) (hy : ‖y‖ < 1) : p y ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff,pi_norm_lt_iff hε]
    intro j
    have hn : ‖Fin.append y.1 y.2 j‖ < 1 := by
      induction j using Fin.addCases
      · rw [Fin.append_left];exact (norm_le_pi_norm _ _).trans_lt (max_lt_iff.mp hy).1
      rw [Fin.append_right];exact (norm_le_pi_norm _ _).trans_lt (max_lt_iff.mp hy).2
    unfold p c
    rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
    simpa using mul_lt_mul_of_pos_left hn hε
  have hp₀ : p 0 = 0 := by ext j;induction j using Fin.addCases <;> simp [p,-Fin.natAdd_eq_addNat]
  refine ⟨⟨k,d,hk,A.g ∘ p,by rw [Function.comp_apply,hp₀,A.center],?_,?_⟩⟩
  · intro y hy
    obtain ⟨hg,hu⟩ := hb (hp' y hy)
    refine ⟨?_,?_⟩
    · intro b t ht ht₀
      have hc : (p ∘ t) 0 = p y := congrArg p ht₀
      exact (hc.symm ▸ hg).comp_at ((hp y).comp_of_eq ht ht₀)
    rw [divisor_ne]
    simpa [p,hc] using hu
  intro e f hf he
  subst x
  let v := A.q ∘ M.chart A.j ∘ f
  have hv : AnalyticAt ℂ v 0 := A.germAnalytic_parameters.plot hf
  have hv₀ : v 0 = 0 := A.origin
  let q := fun t => (fun i : Fin k => c⁻¹ * v t (Fin.castAdd d i),fun i : Fin d => c⁻¹ * v t (Fin.natAdd k i))
  have hq : AnalyticAt ℂ q 0 :=
    (analyticAt_pi_iff.mpr fun _ => analyticAt_const.fun_mul (analyticAt_pi_iff.mp hv _)).prod
      (analyticAt_pi_iff.mpr fun _ => analyticAt_const.fun_mul (analyticAt_pi_iff.mp hv _))
  have hq₀ : q 0 = 0 := by simp [q,hv₀]; exact ⟨rfl,rfl⟩
  have he (t) : p (q t) = v t := by
    funext j
    induction j using Fin.addCases <;> simp [p,q,hc,-Fin.natAdd_eq_addNat]
  refine ⟨q,hq,hq₀,?_⟩
  filter_upwards [hf.eventually_of_near A.recovers] with t ht
  exact (congrArg A.g (he t)).trans (ht (mem_univ _)).2

end ZilberPink.Coordinates.ProjectiveModel
