import ZilberPink.HeckeExcessMap
import ZilberPink.AnalyticScalarImage

/-!
# A locally fixed fractional map in a holomorphic family
-/

namespace ZilberPink.Legendre.HeckeExcess

open Function Set Filter Coordinates
open scoped Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : E} {T : E → Mat 2}

private theorem real_constant {f : E → ℂ} (h : AnalyticAt ℂ f x) (he : ∀ᶠ t in 𝓝 x, (f t).im = 0) :
    ∀ᶠ t in 𝓝 x, f t = f x := by
  have hn : {z : ℂ | z.im = 0} ∉ 𝓝 (f x) := by
    intro hh
    have hc : Tendsto (fun t : ℝ => f x + Complex.I * (t:ℂ)) (𝓝 0) (𝓝 (f x)) := by
      simpa using (show Continuous (fun t : ℝ => f x + Complex.I * (t:ℂ)) by fun_prop).tendsto 0
    obtain ⟨t,ht,he'⟩ := (eventually_mem_nhdsWithin.and ((hc.eventually hh).filter_mono
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).exists
    exact ht (by simpa [he.self_of_nhds] using he')
  have hs : ComplexGerms.ZerosAt (univ : Set E) x := ⟨∅,by simp,by simp⟩
  exact (hs.eventually_eq_of_omitted h hn (he.mono (fun _ hh _ => hh))).mono fun _ hh => hh (mem_univ _)

omit [FiniteDimensional ℂ E] in
theorem analytic_run (h : ∀ i j, AnalyticAt ℂ (fun t => T t i j) x) {r : ℂ} (hd : den (T x) r ≠ 0) :
    AnalyticAt ℂ (fun t => run (T t) r) x :=
  (((h 0 0).mul analyticAt_const).add (h 0 1)).div (((h 1 0).mul analyticAt_const).add (h 1 1)) hd

omit [FiniteDimensional ℂ E] in
theorem not_real_near (h : ∀ i j, AnalyticAt ℂ (fun t => T t i j) x) (hn : ¬ RealMap (T x)) :
    ∀ᶠ t in 𝓝 x, ¬ RealMap (T t) := by
  unfold RealMap at hn
  push Not at hn
  obtain ⟨r,hr,he⟩ := hn
  have hd : den (T x) r ≠ 0 := fun hh => he (by simp [run,hh])
  exact ((Complex.continuous_im.continuousAt.comp (analytic_run h hd).continuousAt).eventually_ne he).mono
    (fun _ hh ht => hh (ht r hr))

theorem proportional_of_real {U : Set E} (hu : IsPreconnected U) (hx : x ∈ U)
    (ha : ∀ t ∈ U, ∀ i j, AnalyticAt ℂ (fun y => T y i j) t) (hd : (T x).det ≠ 0)
    (h : ∀ᶠ t in 𝓝 x, RealMap (T t)) (y : E) (hy : y ∈ U) : ∃ a : ℂ, T y = a • T x := by
  have hh (r : ℝ) (hr : den (T x) r ≠ 0) : Matches (T y) r (run (T x) r) := by
    have he := real_constant (analytic_run (ha x hx) hr) (h.mono fun _ hh => hh _ rfl)
    let F := fun v => T v 0 0 * (r:ℂ) + T v 0 1
    let G := fun v => den (T v) r
    have hF : AnalyticOnNhd ℂ F U := fun u hm => ((ha u hm 0 0).mul analyticAt_const).add (ha u hm 0 1)
    have hG : AnalyticOnNhd ℂ G U := fun u hm => ((ha u hm 1 0).mul analyticAt_const).add (ha u hm 1 1)
    have h₁ : F =ᶠ[𝓝 x] fun v => run (T x) r * G v := by
      filter_upwards [he,(hG x hx).continuousAt.eventually_ne hr] with v hv hn
      exact (div_eq_iff hn).mp hv
    exact hF.eqOn_of_preconnected_of_eventuallyEq (fun _ h => analyticAt_const.mul (hG _ h)) hu hx h₁ hy
  obtain ⟨r,hr⟩ : ∃ r : ℝ, den (T x) r ≠ 0 := by
    by_contra! h'
    exact (infinite_range_of_injective Complex.ofReal_injective)
      ((poles hd).subset (by rintro _ ⟨r,rfl⟩;exact h' r))
  have hfr : ¬ ∀ᶠ t : ℝ in 𝓝 r, (t:ℂ) = (r:ℂ) := by
    intro h'
    obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and (h'.filter_mono
      (show 𝓝[≠] r ≤ 𝓝 r from nhdsWithin_le_nhds))).exists
    exact ht (Complex.ofReal_injective he)
  have he := (show Continuous (fun t : ℝ => den (T x) t) by unfold den;fun_prop).continuousAt.eventually_ne hr
  exact Matches.proportional Complex.continuous_ofReal.continuousAt hfr hd
    (he.mono fun _ h => run_matches h) (he.mono hh)

private theorem finite_interior {I X : Type} [TopologicalSpace X] {U : Set X}
    (ho : IsOpen U) (hu : U.Nonempty) {P : I → X → Prop} (s : Finset I)
    (hc : ∀ i, ∀ x ∈ U, ¬ P i x → ∀ᶠ t in 𝓝 x, ¬ P i t)
    (hs : ∀ x ∈ U, ∃ i ∈ s, P i x) : ∃ i ∈ s, ∃ y ∈ U, ∀ᶠ t in 𝓝 y, P i t := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := hu
    simpa using hs x hx
  | insert i s _ ih =>
    by_cases h : ∀ x ∈ U, P i x
    · obtain ⟨x,hx⟩ := hu
      exact ⟨i,Finset.mem_insert_self ..,x,hx,(ho.eventually_mem hx).mono h⟩
    push Not at h
    obtain ⟨x,hx,hn⟩ := h
    obtain ⟨B,hB,hBo,hxB⟩ := mem_nhds_iff.mp ((ho.eventually_mem hx).and (hc i x hx hn))
    obtain ⟨j,hj,y,hy,he⟩ := ih hBo ⟨x,hxB⟩ (fun j y hy => hc j y (hB hy).1) (by
      intro y hy
      obtain ⟨j,hj,hp⟩ := hs y (hB hy).1
      exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (fun hh => (hB hy).2 (hh ▸ hp)),hp⟩)
    exact ⟨j,Finset.mem_insert_of_mem hj,y,(hB hy).1,he⟩

theorem fixed_of_real_cover {I : Type} [Finite I] {F : I → E → Mat 2}
    (ha : ∀ k i j, AnalyticAt ℂ (fun t => F k t i j) x)
    (hd : ∀ᶠ t in 𝓝 x, ∀ k, (F k t).det ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, ∃ k, RealMap (F k t)) :
    ∃ k, ∀ᶠ t in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ F k t = a • F k x := by
  classical
  letI := Fintype.ofFinite I
  have hh := eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (ha k i j).eventually_analyticAt
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hh.and (hd.and he))
  obtain ⟨k,_,y,hy,hk⟩ := finite_interior (P:=fun k t => RealMap (F k t)) Metric.isOpen_ball
    ⟨x,Metric.mem_ball_self hr⟩ Finset.univ (fun i z hz => not_real_near ((hb hz).1 i))
    (fun z hz => by obtain ⟨k,hk⟩ := (hb hz).2.2;exact ⟨k,Finset.mem_univ _,hk⟩)
  have hp (t) (ht : t ∈ Metric.ball x r) : ∃ a : ℂ, a ≠ 0 ∧ F k t = a • F k y := by
    obtain ⟨a,ha⟩ := proportional_of_real (convex_ball _ _).isPreconnected hy
      (fun _ h => (hb h).1 k) ((hb hy).2.1 k) hk t ht
    exact ⟨a,fun h => (hb ht).2.1 k (by simp [ha,h,Matrix.det_fin_two]),ha⟩
  obtain ⟨b,hb,he⟩ := hp x (Metric.mem_ball_self hr)
  refine ⟨k,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with t ht
  obtain ⟨a,ha,he'⟩ := hp t ht
  exact ⟨a/b,div_ne_zero ha hb,by rw [he,smul_smul,div_mul_cancel₀ a hb,he']⟩

end
end ZilberPink.Legendre.HeckeExcess
