import ZilberPink.ArcParameter
import ZilberPink.ArithmeticOrbitDisk

/-!
# Testing an analytic scalar along a ramified ray through a prescribed point
-/

namespace ZilberPink.Separation

open Set Function Filter Coordinates Metric
open scoped Topology
noncomputable section

private theorem ramified_parameter {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hc : ¬ ∀ᶠ t in 𝓝 0, f t = f 0) :
    ∃ (n : ℕ) (p : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, f (p t) - f 0 = t^n := by
  have ha : AnalyticAt ℂ (fun z => f z - f 0) 0 := hf.sub analyticAt_const
  obtain ⟨n,g,hg,h₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by simpa only [sub_eq_zero] using hc)
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh := he.self_of_nhds
    rw [sub_self,h,pow_zero,one_smul] at hh
    exact h₀ hh.symm
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) hn
  have hz₀ : z ≠ 0 := fun h => h₀ (by rw [← hz,h,zero_pow hn.ne'])
  obtain ⟨q,hq,hq₀,_,hpow⟩ := ComplexGerms.Arc.power_inverse hn hz₀
  rw [hz] at hq hq₀ hpow
  let u := fun t => t * q (g t)
  have hu : AnalyticAt ℂ u 0 := analyticAt_id.mul (hq.comp hg)
  have hu₀ : u 0 = 0 := zero_mul _
  have hd : deriv u 0 ≠ 0 := by
    have hh := ((hasDerivAt_id' (0:ℂ)).mul (hq.comp hg).differentiableAt.hasDerivAt).deriv
    change deriv u 0 = 1 * q (g 0) + 0 * _ at hh
    rw [hh,one_mul,zero_mul,add_zero,hq₀]
    exact hz₀
  have hv : ∀ᶠ t in 𝓝 0, f t - f 0 = u t ^ n := by
    filter_upwards [he,hg.continuousAt.eventually hpow] with t he hp
    simpa only [u,mul_pow,hp,sub_zero,smul_eq_mul] using he
  let p := hu.hasStrictDerivAt.localInverse u (deriv u 0) 0 hd
  have hp : AnalyticAt ℂ p (u 0) := hu.analyticAt_localInverse hd
  have hp₀ : p (u 0) = 0 := (hu.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hr : ∀ᶠ t in 𝓝 (u 0), u (p t) = t := hu.hasStrictDerivAt.eventually_right_inverse hd
  rw [hu₀] at hp hp₀ hr
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [hp₀] using hp.continuousAt.tendsto
  exact ⟨n,p,hn,hp,hp₀,(hr.and (ht.eventually hv)).mono fun t h => h.2.trans (congrArg (·^n) h.1)⟩

theorem ray_of_nonconstant {k : ℕ} {f : Vec k → ℂ} (hf : AnalyticAt ℂ f 0)
    (hc : ¬ ∀ᶠ t in 𝓝 0, f t = f 0) :
    ∃ (n : ℕ) (g : ℂ → Vec k), 0 < n ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, f (g t) - f 0 = t^n := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨v,hv,ht⟩ := ((not_eventually.mp hc).and_eventually (ball_mem_nhds _ hr)).exists
  let a := fun z : ℂ => f (z • v)
  have h₀ : a 0 = f 0 := congrArg f (zero_smul _ _)
  have ha : AnalyticOnNhd ℂ a (closedBall 0 1) := by
    intro z hz
    have h₁ : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have h₂ : z • v ∈ ball 0 r := mem_ball_zero_iff.mpr (by
      rw [norm_smul];exact (mul_le_of_le_one_left (norm_nonneg v) h₁).trans_lt (mem_ball_zero_iff.mp ht))
    exact (h h₂).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  have he : ¬ ∀ᶠ t in 𝓝 0, a t = a 0 := by
    intro hh
    have h₁ : a 1 = a 0 := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_closedBall 0 1).isPreconnected (by simp) hh (by simp)
    exact hv (by simpa only [a,one_smul,zero_smul] using h₁)
  obtain ⟨n,p,hn,hp,hp₀,he⟩ := ramified_parameter (ha 0 (by simp)) he
  exact ⟨n,fun t => p t • v,hn,hp.smul analyticAt_const,by simp [hp₀],by
    rw [h₀] at he
    exact he⟩

end
end ZilberPink.Separation
