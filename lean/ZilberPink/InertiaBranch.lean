import ZilberPink.InertiaPlace
import ZilberPink.RiemannArithmeticLoops

/-!
# Controlled functions along an unramified branch
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (b : Place)

def HasBranch : Prop :=
  ∃ F : ℂ → M.Ω, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ContinuousAt F t ∧ (M.π (F t)).val = b.input t

theorem nearby {A : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A t) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ᶠ z in 𝓝 t, A z := by
  filter_upwards [(eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  exact (ht.and (eventually_ne_nhds hn)).mono fun _ h => h.1 h.2

variable {M b}

theorem scaled_branch {H : M.Ω → ℂ} (hH : M.S.Controlled H) {F : ℂ → M.Ω}
    (hF : ∀ᶠ t in 𝓝[≠] (0:ℂ), ContinuousAt F t ∧ (M.π (F t)).val = b.input t) :
    ∃ (N : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t / t^N = H (F t) := by
  have ha : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (H ∘ F) t := by
    filter_upwards [nearby hF,self_mem_nhdsWithin] with t ht hn
    obtain ⟨hc,he⟩ := ht.self_of_nhds
    obtain ⟨g,hg,hg'⟩ := hH.germ (F t)
    rw [he] at hg
    apply (hg.comp_of_eq (b.analytic_input hn) rfl).congr
    filter_upwards [ht,hc.eventually hg'] with z hz hz'
    exact (congrArg g hz.2.symm).trans hz'.symm
  obtain ⟨C,N,hC,h⟩ := hH.growth
  obtain ⟨B,hB⟩ := b.norm_scaled
  let f := fun t : ℂ => t^(N+1)*H (F t)
  have he : f 0 = 0 := by simp [f]
  have hb : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖f t‖ ≤ ‖t‖*C*B^N := by
    filter_upwards [hF,hB] with t ht hb
    have hh := h (F t)
    change ‖H (F t)‖ ≤ C * (1+‖(M.π (F t)).val‖)^N at hh
    rw [ht.2] at hh
    calc
      _ = ‖t‖^(N+1) * ‖H (F t)‖ := by rw [show f t = _ from rfl,norm_mul,norm_pow]
      _ ≤ ‖t‖^(N+1) * (C * (1+‖b.input t‖)^N) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ‖t‖*C*(‖t‖*(1+‖b.input t‖))^N := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb N) (by positivity)
  have hc : ContinuousAt f 0 := by
    change Tendsto f (𝓝 0) (𝓝 (f 0))
    rw [he]
    refine squeeze_zero_norm' (a := fun t : ℂ => ‖t‖*C*B^N) ?_ ?_
    · filter_upwards [eventually_nhdsWithin_iff.mp hb] with t ht
      by_cases hn : t = 0
      · simp [hn,he]
      exact ht hn
    have hh : Continuous (fun t : ℂ => ‖t‖*C*B^N) := by fun_prop
    simpa using hh.tendsto 0
  refine ⟨N+1,f,Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (ha.mono fun _ ht => ((analyticAt_id.fun_pow _).fun_mul ht).differentiableAt) hc,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ ht)

end
end ZilberPink.RiemannCover.Inertia
