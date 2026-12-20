import ZilberPink.BoundaryFamilyPull
import ZilberPink.ACXEnds
import ZilberPink.HodgeRamifiedScalar

/-!
# Meromorphic logarithmic frames under holomorphic ramification
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates Filter Set BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {f : ℂ → ℂ} {p : ℂ} {A B : ℂ → Mat r}

private theorem exists_log_slope (hf : AnalyticAt ℂ f p) (hn : ∀ᶠ z in 𝓝[≠] p, f z ≠ f p) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 p, ‖z-p‖ * ‖deriv f z‖ ≤ L * ‖f z-f p‖ := by
  have ha : AnalyticAt ℂ (fun z => f z-f p) p := hf.fun_sub analyticAt_const
  obtain ⟨n,g,hg,hg₀,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro he
    obtain ⟨z,hz,h⟩ := (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hz (sub_eq_zero.mp h))
  have h : f =ᶠ[𝓝 p] fun z => (z-p)^n*g z + f p := he.mono fun _ ht => sub_eq_iff_eq_add.mp ht
  let q := fun z => (n:ℂ)+(z-p)*deriv g z / g z
  have hq : AnalyticAt ℂ q p :=
    analyticAt_const.fun_add (((analyticAt_id.fun_sub analyticAt_const).fun_mul hg.deriv).fun_div hg hg₀)
  refine ⟨‖q p‖+1,by positivity,?_⟩
  filter_upwards [h.eventuallyEq_nhds,hg.eventually_analyticAt,hg.continuousAt.eventually_ne hg₀,
    hq.continuousAt.norm.eventually_lt_const (lt_add_one _)] with z hz hu hv hw
  have hh : (z-p)*deriv f z = q z * (f z - f p) := by
    have hd := (((hasDerivAt_id' z).sub_const p).fun_pow n).fun_mul hu.differentiableAt.hasDerivAt
    rw [hz.deriv_eq,(hd.add_const (f p)).deriv,hz.self_of_nhds,add_sub_cancel_right]
    unfold q
    cases n with
    | zero => simp [hv]
    | succ n =>
      simp only [Nat.succ_sub_one,pow_succ,mul_one]
      field_simp
  rw [← norm_mul,hh,norm_mul]
  exact mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)

theorem LogFrameAt.congr_off (h : LogFrameAt A p) (he : A =ᶠ[𝓝[≠] p] B) : LogFrameAt B p := by
  obtain ⟨C,T,K,hc,hd,ht⟩ := h
  exact ⟨C,T,K,hc,hd,(ht.and he).mono fun _ h => h.2 ▸ h.1⟩

theorem LogFrameAt.ramified (h : LogFrameAt A (f p)) (hf : AnalyticAt ℂ f p) (hn : ∀ᶠ z in 𝓝[≠] p, f z ≠ f p) :
    LogFrameAt (pull f A) p := by
  obtain ⟨C,T,K,hc,hd,ht⟩ := h
  obtain ⟨L,hL,he⟩ := exists_log_slope hf hn
  have htf : Tendsto f (𝓝[≠] p) (𝓝[≠] (f p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hn⟩
  refine ⟨C ∘ f,pull f T,L*K,hc.comp_analyticAt hf,hd.comp_analyticAt hf,?_⟩
  filter_upwards [htf.eventually ht,hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    he.filter_mono nhdsWithin_le_nhds] with z hz ha he
  refine ⟨hz.1,?_,?_⟩
  · apply (hz.2.1.scomp z ha.differentiableAt.hasDerivAt).congr_deriv
    simp only [pull,Function.comp_apply,smul_sub,smul_mul_assoc,mul_smul_comm]
  rw [pull,norm_smul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hz.2.2 hL)

theorem LogFrameAt.of_analytic (h : AnalyticAt ℂ A p) : LogFrameAt A p := by
  have he : ContinuousAt (fun z => ‖z-p‖ * ‖A z‖) p :=
    (continuousAt_id.sub continuousAt_const).norm.mul h.continuousAt.norm
  exact logFrameAt_of_bound (K:=1) ((he.eventually_lt_const (by simp)).filter_mono nhdsWithin_le_nhds |>.mono fun _ ht => ht.le)

end
end ZilberPink.Fuchsian
