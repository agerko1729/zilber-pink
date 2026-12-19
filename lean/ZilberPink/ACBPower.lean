import ZilberPink.ZMHalfplane

/-!
# A cyclic pullback on the punctured disk

A function on the covering half plane invariant by
m periods descends through the power map. Local
branches of the logarithm give identical values.
-/

namespace ZilberPink.Energy.Hermitian.EndCover

open Set Filter
open scoped Topology

noncomputable def powerDisk (p : ℂ) (r : ℝ) (m : ℕ) (z : ℂ) := p + (r : ℂ) * Complex.I * z^m

noncomputable def logParameter (k : ℝ) (m : ℕ) (z : ℂ) := Complex.I - (↑((m:ℝ)/k) : ℂ) * z * Complex.I

variable {k r R : ℝ} {m : ℕ} {p : ℂ}

theorem exists_positive_parameter (p : ℂ) (hr : 0 < r) (hr' : r < R) :
    ∃ k : ℝ, 0 < k ∧ MapsTo (param p r k) upper (finiteEnd p R) := by
  let k := Real.log (R/r)
  have hk : 0 < k := Real.log_pos ((one_lt_div hr).mpr hr')
  refine ⟨k,hk,fun z hz => ?_⟩
  have he : Real.exp k = R/r := Real.exp_log (div_pos (hr.trans hr') hr)
  change 0 < ‖param p r k z - p‖ ∧ ‖param p r k z - p‖ < R
  rw [param_norm p hr]
  refine ⟨mul_pos hr (Real.exp_pos _),?_⟩
  have h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (show k * (1-z.im) < k by
    linarith only [mul_pos hk hz])) hr
  rwa [he,mul_div_cancel₀ _ hr.ne'] at h

theorem analytic_powerDisk (p : ℂ) (r : ℝ) (m : ℕ) (z : ℂ) : AnalyticAt ℂ (powerDisk p r m) z :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow m))

theorem logParameter_mem (hk : 0 < k) (m : ℕ) {z : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) :
    logParameter k m z ∈ upper := by
  have he : z.re ≤ 0 := by simpa [Complex.norm_exp] using hz
  have h : (m : ℝ) / k * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) he
  change 0 < (logParameter k m z).im
  simp only [logParameter,Complex.sub_im,Complex.I_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_re,mul_one,mul_zero,zero_mul,add_zero,sub_zero]
  linarith only [h]

theorem param_logParameter (p : ℂ) (r : ℝ) (hk : k ≠ 0) (m : ℕ) (z : ℂ) :
    param p r k (logParameter k m z) = powerDisk p r m (Complex.exp z) := by
  have he : (k : ℂ) * (logParameter k m z - Complex.I) * Complex.I = m * z := by
    unfold logParameter
    have hh : (k : ℂ) * (↑((m:ℝ)/k) : ℂ) = (m : ℂ) := by
      rw [← Complex.ofReal_mul,mul_div_cancel₀ _ hk,Complex.ofReal_natCast]
    rw [← hh]
    ring_nf
    simp [Complex.I_sq]
  rw [param,he,Complex.exp_nat_mul,powerDisk]

theorem logParameter_translate (k : ℝ) (m : ℕ) (z : ℂ) :
    logParameter k m (z + 2 * (Real.pi : ℂ) * Complex.I) = logParameter k m z + ((m * stride k : ℝ) : ℂ) := by
  unfold logParameter stride
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem logParameter_eq_of_exp {Y : Type*} {F : ℂ → Y} (hk : 0 < k)
    (hf : ∀ t ∈ upper, F (t + ((m * stride k : ℝ) : ℂ)) = F t)
    {z v : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) (he : Complex.exp z = Complex.exp v) :
    F (logParameter k m z) = F (logParameter k m v) := by
  classical
  let G := fun t => if ‖Complex.exp t‖ ≤ 1 then F (logParameter k m t) else F 0
  have hp : Function.Periodic G (2 * (Real.pi : ℂ) * Complex.I) := by
    intro t
    simp only [G,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,logParameter_translate]
    split
    · exact hf _ (logParameter_mem hk m ‹_›)
    rfl
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hh : G z = G v := by rw [hn,hp.int_mul n]
  simpa only [G,if_pos hz,if_pos (he ▸ hz)] using hh

theorem logParameter_local {Y : Type*} {F : ℂ → Y} (hk : 0 < k)
    (hf : ∀ t ∈ upper, F (t + ((m * stride k : ℝ) : ℂ)) = F t)
    {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < 1) :
    ∃ g : ℂ → ℂ, ContinuousAt g z ∧ g z = logParameter k m (Complex.log z) ∧
      ∀ᶠ t in 𝓝 z, g t ∈ upper ∧ param p r k (g t) = powerDisk p r m t ∧
        F (logParameter k m (Complex.log t)) = F (g t) := by
  let b := fun t : ℂ => Complex.log (t/z) + Complex.log z
  have hb : AnalyticAt ℂ b z :=
    ((analyticAt_clog Complex.one_mem_slitPlane).comp_of_eq (analyticAt_id.div analyticAt_const hn)
      (div_self hn)).add analyticAt_const
  have hc : Continuous (logParameter k m) := by unfold logParameter; fun_prop
  refine ⟨logParameter k m ∘ b, hc.continuousAt.comp hb.continuousAt, by simp [b,hn], ?_⟩
  filter_upwards [eventually_ne_nhds hn,continuousAt_id.norm.eventually_lt continuousAt_const hz] with t ht h₁
  have he : Complex.exp (b t) = t := by
    rw [show b t = _ + _ from rfl,Complex.exp_add,Complex.exp_log (div_ne_zero ht hn),Complex.exp_log hn,div_mul_cancel₀ _ hn]
  have he' := Complex.exp_log ht
  exact ⟨logParameter_mem hk m (he.symm ▸ h₁.le),(param_logParameter p r hk.ne' m _).trans
    (congrArg _ he),logParameter_eq_of_exp hk hf (he'.symm ▸ h₁.le) (he'.trans he.symm)⟩

end ZilberPink.Energy.Hermitian.EndCover
