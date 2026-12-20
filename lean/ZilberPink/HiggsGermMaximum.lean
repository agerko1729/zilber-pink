import ZilberPink.HiggsGermZero
import ZilberPink.ACHParameter
import ZilberPink.NBGerm

/-!
# The logarithmic maximum principle for a graded section

In a flat marking a holomorphic lift and its derivative
belong to the same step. The projection to the
corresponding layer is flat if its energy has a local
maximum. This property persists under holomorphic
rescaling of the lift.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Matrix Filter SplitAnalytic FixedPart FiniteMonodromy PuncturedLine
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {v : ℂ → Vec r} {x : ℂ}

structure Section (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (p : ℤ) (v : ℂ → Vec r) (x : ℂ) : Prop where
  horizontal : ∀ᶠ t in 𝓝 x, HorizontalAt w a Q H t
  analytic : AnalyticAt ℂ v x
  kernel : ∀ᶠ t in 𝓝 x, v t ∈ step a (H t) p ∧ deriv v t ∈ step a (H t) p

def value (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : ℂ → Mat r)
    (p : ℤ) (v : ℂ → Vec r) (t : ℂ) : ℝ := energy w p Q (hodgeComponent a (H t) (v t) p)

theorem value_scale (g : ℂ → ℂ) (z : ℂ) :
    value w a Q H p (fun t => g t • v t) z = ‖g z‖^2 * value w a Q H p v z := by
  simp only [value,component_eq,mulVec_smul,← smul_sub,energy_smul]

variable (S : Section w a Q H p v x)

include S

theorem Section.scale {g : ℂ → ℂ} (hg : AnalyticAt ℂ g x) : Section w a Q H p (fun t => g t • v t) x := by
  refine ⟨S.horizontal,hg.smul S.analytic,?_⟩
  filter_upwards [S.kernel,S.analytic.eventually_analyticAt,hg.eventually_analyticAt] with z hz hv hg
  let G := stepSpace a (H z) p
  refine ⟨G.smul_mem _ hz.1,?_⟩
  change deriv (g • v) z ∈ _
  rw [(hg.differentiableAt.hasDerivAt.smul hv.differentiableAt.hasDerivAt).deriv]
  exact G.add_mem (G.smul_mem _ hz.2) (G.smul_mem _ hz.1)

theorem Section.continuous : ContinuousAt (value w a Q H p v) x := by
  obtain ⟨F,hF,_,he⟩ := exists_frame S.horizontal
  have hp := S.horizontal.mono fun _ ht => ht.1
  have hc (q : ℤ) := continuousAt_mulVec (continuousAt_projector hF.continuousAt he hp q) S.analytic.continuousAt
  unfold value
  simp_rw [component_eq]
  exact continuous_energy.continuousAt.comp ((hc p).sub (hc (p+1)))

theorem Section.flat (hm : IsLocalMax (value w a Q H p v) x) :
    ∀ᶠ z in 𝓝 x, hodgeComponent a (H z) (v z) p = hodgeComponent a (H x) (v x) p := by
  let s := fun t : ℂ => x+t
  have he : s 0 = x := add_zero _
  have ht : Tendsto s (𝓝 0) (𝓝 x) := he ▸ (continuous_const.add continuous_id).tendsto 0
  have hs (t : ℂ) : AnalyticAt ℂ s t := analyticAt_const.add analyticAt_id
  have hh : ∀ᶠ t in 𝓝 0, HorizontalAt w a Q (H ∘ s) t :=
    (ht.eventually S.horizontal).mono fun t h => HodgeMinors.horizontal_comp h (hs t)
  have hv := S.analytic.comp_of_eq (hs 0) he
  have hd : ∀ᶠ t in 𝓝 0, (v ∘ s) t ∈ step a ((H ∘ s) t) p ∧ deriv (v ∘ s) t ∈ step a ((H ∘ s) t) p := by
    filter_upwards [ht.eventually S.kernel] with t h
    change v (x+t) ∈ _ ∧ fderiv ℂ (fun u => v (x+u)) t 1 ∈ _
    rwa [fderiv_comp_add_left]
  have hmax : IsLocalMax (value w a Q (H ∘ s) p (v ∘ s)) 0 := by
    filter_upwards [ht.eventually hm] with t h
    change value w a Q H p v (s t) ≤ value w a Q H p v (s 0)
    rwa [he]
  have h := maximum_zero hh hv hd hmax
  have hn : Tendsto (fun z : ℂ => z-x) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => z-x) by fun_prop).tendsto x
  filter_upwards [hn.eventually h] with z hz
  simpa [s] using hz

theorem Section.log_maximum (hx : 0 < value w a Q H p v x) :
    MaximumGerm (fun z => Real.log (value w a Q H p v z)) x := by
  intro b hb hm
  let g := fun z => Complex.exp (b z / 2)
  have hg : AnalyticAt ℂ g x := analyticAt_cexp.comp hb.div_const
  have he : ∀ᶠ z in 𝓝 x, value w a Q H p (fun t => g t • v t) z =
      Real.exp (Real.log (value w a Q H p v z) + (b z).re) := by
    filter_upwards [S.continuous.eventually (lt_mem_nhds hx)] with z hz
    rw [value_scale,Real.exp_add,Real.exp_log hz,mul_comm]
    have hh : 2 * (b z / 2).re = (b z).re := by simp; ring
    rw [show g z = _ from rfl,Complex.norm_exp,pow_two,← Real.exp_add,← two_mul,hh]
  have hmax : IsLocalMax (value w a Q H p (fun t => g t • v t)) x := by
    filter_upwards [he,hm] with t ht hm
    rw [ht,he.self_of_nhds]
    exact Real.exp_le_exp.mpr hm
  filter_upwards [(S.scale hg).flat hmax,he] with z hz hez
  apply Real.exp_injective
  rw [← hez,← he.self_of_nhds]
  exact congrArg (energy w p Q) hz

end
end ZilberPink.Coordinates.HiggsGerm
