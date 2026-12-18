import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity
import ZilberPink.AnalyticBoundary
import ZilberPink.AnalyticTranslation
import ZilberPink.GenericFilter

/-!
# Removability across the zeros of a holomorphic germ

Take a small circle in a complex line that avoids the exceptional
zeros. The Cauchy integral of the translated circle is analytic in
the translation parameter. On lines through regular points,
one-variable removability identifies this integral with the germ.
-/

namespace ZilberPink.ComplexGerms

open Filter Metric Set Coordinates.Weierstrass
open scoped Topology

/-- A bounded function analytic off the zeros of a nonzero analytic
function on the unit disc extends holomorphically there. -/
private theorem extends_disc {e f : ℂ → ℂ} {C : ℝ}
    (he : AnalyticOnNhd ℂ e (ball 0 1)) (he₀ : e 0 ≠ 0)
    (ha : ∀ z ∈ ball 0 1, e z ≠ 0 → AnalyticAt ℂ f z)
    (hb : ∀ z ∈ ball 0 1, e z ≠ 0 → ‖f z‖ ≤ C) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ∀ z, e z ≠ 0 → g z = f z := by
  let g := fun z => if e z = 0 then limUnder (𝓝[≠] z) f else f z
  have hfg (z) (h : e z ≠ 0) : g z = f z := if_neg h
  refine ⟨g, ?_, hfg⟩
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases hn : e z ≠ 0
  · have h : f =ᶠ[𝓝 z] g := ((he z hz).continuousAt.eventually_ne hn).mono
      fun v hv => (hfg v hv).symm
    exact ((ha z hz hn).congr h).differentiableAt
  have hz₀ : e z = 0 := not_ne_iff.mp hn
  have ht : ∀ᶠ v in 𝓝[≠] z, e v ≠ 0 := by
    apply (he z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    exact he₀ (he.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 1).isPreconnected hz h (mem_ball_self zero_lt_one))
  let S := {v ∈ ball 0 1 | v ≠ z → e v ≠ 0}
  have hS : S ∈ 𝓝 z := inter_mem (isOpen_ball.mem_nhds hz) (eventually_nhdsWithin_iff.mp ht)
  have hd : DifferentiableOn ℂ f (S \ {z}) :=
    fun v hv => (ha v hv.1.1 (hv.1.2 hv.2)).differentiableAt.differentiableWithinAt
  have hc : BddAbove ((norm ∘ f) '' (S \ {z})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hb v hv.1.1 (hv.1.2 hv.2)
  have hg := Complex.differentiableOn_update_limUnder_of_bddAbove hS hd hc
  apply (hg.differentiableAt hS).congr_of_eventuallyEq
  filter_upwards [hS] with v hv
  by_cases hvz : v = z
  · subst v
    simp [g, hz₀]
  · simp [hvz, hfg v (hv.2 hvz)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {e f : E → ℂ}

private theorem line_mem {v y : E} {r : ℝ} (hv : ‖v‖ < r / 2)
    (hy : y ∈ ball x (r / 2)) {z : ℂ} (hz : ‖z‖ ≤ 1) : y + z • v ∈ ball x r := by
  have hb : ‖z • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    simpa using mul_le_mul_of_nonneg_right hz (norm_nonneg v)
  rw [mem_ball, dist_eq_norm] at hy ⊢
  rw [show y + z • v - x = (y - x) + z • v by abel]
  linarith [norm_add_le (y - x) (z • v)]

private theorem line_analytic (x v : E) (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => x + w • v) z :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

private theorem exists_regular_circle {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ e (ball x r)) (hn : ∃ᶠ y in 𝓝 x, e y ≠ 0) :
    ∃ (v : E) (s : ℝ), ‖v‖ < r / 2 ∧ 0 < s ∧ s < 1 ∧
      ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) s, e (y + z • v) ≠ 0 := by
  obtain ⟨b, hb, hb'⟩ := (hn.and_eventually (ball_mem_nhds x (half_pos hr))).exists
  let v := b - x
  have hv : ‖v‖ < r / 2 := by simpa [v, dist_eq_norm] using hb'
  let p := fun z : ℂ => e (x + z • v)
  have hmem {z : ℂ} (hz : ‖z‖ ≤ 1) : x + z • v ∈ ball x r :=
    line_mem hv (mem_ball_self (half_pos hr)) hz
  have hp : AnalyticOnNhd ℂ p (closedBall 0 1) := by
    intro z hz
    exact (ha _ (hmem (by simpa using hz))).comp_of_eq (line_analytic x v z) rfl
  have h₀ : (0 : ℂ) ∈ closedBall 0 1 := by simp
  have ht : ∀ᶠ z in 𝓝[≠] 0, p z ≠ 0 := by
    apply (hp 0 h₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro h
    have h₁ : p 1 = 0 := hp.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_closedBall 0 1).isPreconnected h₀ h (by simp)
    exact hb (by simpa [p, v] using h₁)
  obtain ⟨t, ht, htest⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min ht zero_lt_one)
  refine ⟨v, s, hv, hs, hs'.trans_le (min_le_right _ _), ?_⟩
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro z hz
  have hzs : ‖z‖ = s := by simpa using hz
  have hzt : z ∈ ball 0 t := by simpa [hzs] using hs'.trans_le (min_le_left _ _)
  have hpz := htest hzt (norm_pos_iff.mp (hzs.symm ▸ hs))
  have hm := hmem (hzs.le.trans (hs'.le.trans (min_le_right _ _)))
  have hc : ContinuousAt (fun q : E × ℂ => q.1 + q.2 • v) (x, z) :=
    continuousAt_fst.add (continuousAt_snd.smul continuousAt_const)
  exact hc.tendsto.eventually ((ha _ hm).continuousAt.eventually_ne hpz)

/-- Holomorphic regularity and boundedness outside the exceptional
zeros suffice. The original function may take arbitrary values there. -/
theorem removable_of_generic_bound (h : ∀ᶠ y in generic x, AnalyticAt ℂ f y)
    {C : ℝ} (hb : ∀ᶠ y in generic x, ‖f y‖ ≤ C) :
    ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[generic x] g := by
  obtain ⟨e, ha, hn, hf⟩ := eventually_generic_iff.mp (h.and hb)
  obtain ⟨r, hr, ha'⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hf)
  obtain ⟨v, s, hv, hs, hs', hne⟩ := exists_regular_circle hr (fun _ hy => (ha' hy).1) hn
  let p : C(Boundary s, E) := ⟨fun z => x + z.val • v, by fun_prop⟩
  have hp (z : Boundary s) : AnalyticAt ℂ f (p z) := by
    have hm := line_mem hv (mem_ball_self (x := x) (half_pos hr))
      (show ‖z.val‖ ≤ 1 by simpa using hs'.le)
    exact ((ha' hm).2 (hne.self_of_nhds _ z.property)).1
  obtain ⟨H, hH, he⟩ := analytic_translation p hp
  let L := cauchyIntegral hs.le
  let u := Ring.inverse (coordinate s - (0 : ℂ) • 1)
  let g := fun y => L (H (y - x) * u)
  have hsub : AnalyticAt ℂ (fun y : E => y - x) x := analyticAt_id.sub analyticAt_const
  have hht : Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using hsub.continuousAt.tendsto
  have hg : AnalyticAt ℂ g x :=
    (L.analyticAt _).comp ((hH.comp_of_eq hsub (sub_self x)).mul analyticAt_const)
  refine ⟨g, hg, e, ha, hn, ?_⟩
  filter_upwards [ball_mem_nhds x (half_pos hr), hne, hht.eventually he] with y hy hne he hey
  let q := fun z : ℂ => y + z • v
  have hq₀ : q 0 = y := by simp [q]
  have hq (z : ℂ) (hz : z ∈ ball 0 1) : q z ∈ ball x r :=
    line_mem hv hy (by simpa using (mem_ball.mp hz).le)
  have hea : AnalyticOnNhd ℂ (e ∘ q) (ball 0 1) :=
    fun z hz => (ha' (hq z hz)).1.comp (line_analytic y v z)
  have hen : (e ∘ q) 0 ≠ 0 := by simpa [hq₀] using hey
  obtain ⟨F, hF, hFg⟩ := extends_disc (f := f ∘ q) hea hen
    (fun z hz hz' => ((ha' (hq z hz)).2 hz').1.comp (line_analytic y v z))
    (fun z hz hz' => ((ha' (hq z hz)).2 hz').2)
  have hF₀ : F 0 = f y := by simpa [hq₀] using hFg 0 hen
  have hbd (z : Boundary s) : H (y - x) z = F z.val := by
    rw [he z, hFg _ (hne z.val z.property)]
    change f (y - x + (x + z.val • v)) = f (y + z.val • v)
    rw [← add_assoc, sub_add_cancel]
  rw [← hF₀]
  exact boundary_formula hs.le (hF.mono (closedBall_subset_ball hs')) (by simpa using hs)
    (H (y - x)) hbd

theorem removable (h : ∀ᶠ y in generic x, AnalyticAt ℂ f y)
    (hb : ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C) :
    ∃ g, AnalyticAt ℂ g x ∧ f =ᶠ[generic x] g := by
  obtain ⟨C, hb⟩ := hb
  exact removable_of_generic_bound h (hb.filter_mono generic_le_nhds)

end ZilberPink.ComplexGerms
