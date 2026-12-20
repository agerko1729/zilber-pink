import ZilberPink.SpinInnerPieces

/-!
# An analytic ray with no constant germ is immersed off isolated points
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

variable {f : ℂ → Vec r} {x : ℂ}

theorem moving_ray (hf : AnalyticAt ℂ f x) (hx : f x ≠ 0)
    (hn : ¬ ∀ᶠ t in 𝓝 x, ∃ a : ℂ, f x = a • f t) :
    ∀ᶠ t in 𝓝[≠] x, ∀ c : ℂ, deriv f t ≠ c • f t := by
  obtain ⟨i,hi⟩ : ∃ i, f x i ≠ 0 := by by_contra! h;exact hx (funext h)
  let v : ℂ → Vec r := fun t j => f t j / f t i
  have hh := analyticAt_pi_iff.mp hf
  have hv : AnalyticAt ℂ v x := analyticAt_pi_iff.mpr fun j => (hh j).div (hh i) hi
  have hd : ∀ᶠ t in 𝓝[≠] x, deriv v t ≠ 0 := by
    refine hv.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun h => ?_)
    obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp (hv.eventually_analyticAt.and h)
    apply hn
    filter_upwards [Metric.ball_mem_nhds _ hs] with t ht
    have he' : v x = v t := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun _ hu => (he hu).1.differentiableAt.differentiableWithinAt)
      (fun _ hu => (he hu).2) (Metric.mem_ball_self hs) ht
    refine ⟨f x i / f t i,funext fun j => ?_⟩
    have he'' : f x j / f x i = f t j / f t i := congrFun he' j
    change f x j = f x i / f t i * f t j
    rw [div_eq_iff hi] at he''
    rw [he'']
    ring
  filter_upwards [hd,hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    ((hh i).continuousAt.eventually_ne hi).filter_mono nhdsWithin_le_nhds] with t ht hft hi' c hc
  have h₁ := hft.differentiableAt.hasDerivAt
  rw [hc] at h₁
  have h₂ : HasDerivAt v 0 t := by
    refine hasDerivAt_pi.mpr fun j => ?_
    have he := (hasDerivAt_pi.mp h₁ j).div (hasDerivAt_pi.mp h₁ i) hi'
    have hk : (c*f t j * f t i - f t j * (c*f t i)) / f t i ^ 2 = 0 := by ring
    exact he.congr_deriv hk
  exact ht h₂.deriv

end
end ZilberPink.Fuchsian.SpinSquare
