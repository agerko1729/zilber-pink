import ZilberPink.PrimeChartOpen
import ZilberPink.AffineArc

/-!
# A complex analytic germ is determined by its values on the real slice
-/

namespace ZilberPink.Precision.RealScale

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Metric
variable {k : ℕ}

def realSlice (k : ℕ) : Set (Vec k) := {u | ∀ i, (u i).im = 0}

theorem realSlice_closed (k : ℕ) : IsClosed (realSlice k) := by
  unfold realSlice
  rw [setOf_forall]
  exact isClosed_iInter fun i => isClosed_eq (Complex.continuous_im.comp (continuous_apply i)) continuous_const

def line (x : Vec k) (t : ℂ) : Vec k := fun i => (x i).re + (x i).im * t

private theorem line_continuous : Continuous (uncurry (line (k:=k))) := by
  apply continuous_pi
  intro i
  let h := (continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : Vec k × ℂ → Vec k))
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp h)).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp h)).mul continuous_snd)

theorem realSlice_identity {x : Vec k} (hx : x ∈ realSlice k) {f : Vec k → ℂ} (ha : AnalyticAt ℂ f x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ realSlice k → f y = 0) : ∀ᶠ y in 𝓝 x, f y = 0 := by
  let B := closedBall (0:ℂ) 2
  have h₀ : (0:ℂ) ∈ B := mem_closedBall_self (by norm_num)
  have hI : Complex.I ∈ B := by simp [B,mem_closedBall,Complex.norm_I]
  have hr (t : ℂ) : line x t = x := by
    funext i
    simp only [line,hx i,Complex.ofReal_zero,zero_mul,add_zero]
    exact Complex.ext rfl (hx i).symm
  have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ B, AnalyticAt ℂ f (line y z) ∧ (line y z ∈ realSlice k → f (line y z) = 0) := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    have hh := line_continuous.tendsto (x,z)
    change Tendsto _ _ (𝓝 (line x z)) at hh
    rw [hr] at hh
    exact hh.eventually (ha.eventually_analyticAt.and hz)
  filter_upwards [he] with y hy
  let g := f ∘ line y
  have hg : AnalyticOnNhd ℂ g B := fun z hz => (hy z hz).1.comp
    (analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hv : ∀ᶠ t in 𝓝 (0:ℂ), g t = 0 := by
    rcases (hg _ h₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,(show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).mono fun t ht => Complex.ofReal_ne_zero.mpr ht⟩
      simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hu : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ∈ B := nhdsWithin_le_nhds (closedBall_mem_nhds _ (by norm_num))
    obtain ⟨t,h₁,h₂⟩ := (ht.eventually (h.and hu)).exists
    exact (h₁ ((hy _ h₂).2 (fun i => by simp [line]))).elim
  have hh := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall _ _).isPreconnected h₀ hv hI
  have he : line y Complex.I = y := funext fun i => Complex.re_add_im (y i)
  simpa only [g,Function.comp_apply,he,Pi.zero_apply] using hh
end
end ZilberPink.Precision.RealScale
