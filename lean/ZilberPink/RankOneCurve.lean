import ZilberPink.ConstantRank
import ZilberPink.CurveEquations

/-!
# Local images of holomorphic maps of rank at most one

Restrict to a complex line on which the map varies. At a
nearby point where the line has nonzero image derivative,
the constant rank theorem gives the same image germ for
the line and for the full map. The analytic equations for
the curve at the original point extend by the identity
principle, even when the original derivative vanishes.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Metric Module Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {d : ℕ} {f : Vec d → E}

private theorem exists_varying_line (hf : AnalyticAt ℂ f 0) (hn : ∃ᶠ t in 𝓝 0, f t ≠ f 0) :
    ∃ v : Vec d, ∃ᶠ z in 𝓝 (0 : ℂ), f (z • v) ≠ f 0 := by
  letI := FiniteDimensional.complete ℂ E
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  obtain ⟨v, hv, hv'⟩ := (hn.and_eventually (ball_mem_nhds 0 hr)).exists
  refine ⟨v, fun h => ?_⟩
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => f (z • v)) (closedBall 0 1) := by
    intro z hz
    have hm : z • v ∈ ball 0 r := by
      rw [mem_ball, dist_zero_right, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg v) (by simpa using hz)).trans_lt (by simpa using hv')
    exact (ha hm).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  have he : (fun z : ℂ => f (z • v)) =ᶠ[𝓝 0] (fun _ => f 0) := h.mono fun _ hv => not_ne_iff.mp hv
  have h₁ : f ((1 : ℂ) • v) = f 0 :=
    hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_closedBall 0 1).isPreconnected (by simp) he (by simp)
  exact hv (by simpa using h₁)

private theorem frequently_fderiv_ne_zero {c : ℂ → E} (hc : AnalyticAt ℂ c 0)
    (hn : ∃ᶠ z in 𝓝 0, c z ≠ c 0) : ∃ᶠ z in 𝓝 0, fderiv ℂ c z ≠ 0 := by
  letI := FiniteDimensional.complete ℂ E
  intro h
  obtain ⟨r, hr, ha⟩ := Metric.mem_nhds_iff.mp (hc.eventually_analyticAt.and h)
  obtain ⟨z, hz, hz'⟩ := (hn.and_eventually (ball_mem_nhds 0 hr)).exists
  exact hz (isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball 0 r).isPreconnected
    (fun t ht => (ha ht).1.differentiableAt.differentiableWithinAt)
    (fun t ht => not_ne_iff.mp (ha ht).2) hz' (mem_ball_self hr))

/-- Where the curve has nonzero derivative, the whole image
germ is recovered from the curve. -/
private theorem image_le_curve_of_regular {b : ℂ → Vec d} {z : ℂ}
    (hf : AnalyticAt ℂ f (b z)) (hb : AnalyticAt ℂ b z)
    (hr : ∀ᶠ t in 𝓝 (b z), finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ 1)
    (hd : fderiv ℂ (f ∘ b) z ≠ 0) :
    map f (𝓝 (b z)) ≤ map (f ∘ b) (𝓝 z) := by
  let U := (fderiv ℂ f (b z)).toLinearMap.range
  have hu : finrank ℂ U = 1 := by
    refine hr.self_of_nhds.antisymm (Submodule.one_le_finrank_iff.mpr ?_)
    intro he
    have h : fderiv ℂ f (b z) = 0 := ContinuousLinearMap.ext fun y =>
      DFunLike.congr_fun (LinearMap.range_eq_bot.mp he) y
    exact hd (by rw [fderiv_comp _ hf.differentiableAt hb.differentiableAt, h]; simp)
  obtain ⟨P, g, hg, h₀, _, he⟩ := ConstantRank.exists_slice hf (hr.mono fun _ ht => ht.trans_eq hu.symm)
  let T := P ∘ (f ∘ b)
  let H := f ∘ g
  have hT : AnalyticAt ℂ T z := (P.analyticAt _).comp (hf.comp hb)
  have hH : AnalyticAt ℂ H (T z) := hf.comp_of_eq hg h₀
  have hh : f ∘ b =ᶠ[𝓝 z] H ∘ T := hb.continuousAt.tendsto.eventually he
  have hne : (fderiv ℂ T z).toLinearMap ≠ 0 := by
    intro h
    have h' : fderiv ℂ T z = 0 := ContinuousLinearMap.ext fun y => DFunLike.congr_fun h y
    exact hd (by rw [hh.fderiv_eq, fderiv_comp _ hH.differentiableAt hT.differentiableAt, h']; simp)
  have hs := LinearMap.range_eq_top.mpr (surjective_of_nonzero_of_finrank_eq_one hu hne)
  letI := FiniteDimensional.complete ℂ U
  have hm : map T (𝓝 z) = 𝓝 (T z) := hT.hasStrictFDerivAt.map_nhds_eq_of_surj hs
  rw [map_congr hh, ← map_map, hm]
  change f =ᶠ[𝓝 (b z)] H ∘ (P ∘ f) at he
  rw [map_congr he, ← map_map]
  exact map_mono ((P.continuous.continuousAt.comp hf.continuousAt).tendsto)

/-- Local image equality is equality of the pushforwards of
the two neighborhood filters. The curve can be chosen by
restricting the given map to a complex line. -/
theorem exists_curve_of_rank_le_one (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ 1)
    (hn : ∃ᶠ t in 𝓝 0, f t ≠ f 0) :
    ∃ c : ℂ → E, AnalyticAt ℂ c 0 ∧ c 0 = f 0 ∧ (∃ᶠ t in 𝓝 0, c t ≠ c 0) ∧
      map c (𝓝 0) = map f (𝓝 0) := by
  letI := FiniteDimensional.complete ℂ E
  obtain ⟨v, hv⟩ := exists_varying_line hf hn
  let b := fun z : ℂ => z • v
  let c := f ∘ b
  have hb (z) : AnalyticAt ℂ b z := analyticAt_id.smul analyticAt_const
  have h₀ : b 0 = 0 := zero_smul _ _
  have ht : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [h₀] using (hb 0).continuousAt.tendsto
  have hc : AnalyticAt ℂ c 0 := hf.comp_of_eq (hb 0) h₀
  have hc₀ : c 0 = f 0 := congrArg f h₀
  have hcn : ∃ᶠ t in 𝓝 0, c t ≠ c 0 := hc₀.symm ▸ hv
  refine ⟨c, hc, hc₀, hcn, le_antisymm ?_ ?_⟩
  · exact map_map.symm.le.trans (map_mono ht)
  obtain ⟨S, ⟨F, hF, he⟩, hS⟩ := exists_zerosAt_of_curve hc hcn
  have hcs : ∀ᶠ z in 𝓝 0, c z ∈ S := by
    change S ∈ map c (𝓝 0)
    rw [← hS]
    exact self_mem_nhdsWithin
  have hh (q : E → ℂ) (hq : q ∈ F) : ∀ᶠ y in 𝓝 0, q (f y) = 0 := by
    have ha := (hF q hq).comp_of_eq hf hc₀.symm
    obtain ⟨r, hpos, han⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
    have hz : ∀ᶠ t in 𝓝 0, q (c t) = 0 := by
      filter_upwards [hcs, hc.continuousAt.tendsto.eventually he] with t hs ht
      exact ht.mp hs q hq
    obtain ⟨t, htd, htf, htr, htm, htz⟩ := ((frequently_fderiv_ne_zero hc hcn).and_eventually
      ((ht.eventually hf.eventually_analyticAt).and ((ht.eventually hr.eventually_nhds).and
        ((ht.eventually (ball_mem_nhds 0 hpos)).and hz.eventually_nhds)))).exists
    have hzero : q ∘ f =ᶠ[𝓝 (b t)] 0 :=
      image_le_curve_of_regular htf (hb t) htr htd (show {y | q y = 0} ∈ map c (𝓝 t) from htz)
    have hA : AnalyticOnNhd ℂ (q ∘ f) (ball 0 r) := han
    filter_upwards [ball_mem_nhds 0 hpos] with y hy
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 r).isPreconnected htm hzero hy
  rw [← hS, hc₀]
  refine tendsto_nhdsWithin_iff.mpr ⟨hf.continuousAt, ?_⟩
  rw [hc₀] at he
  filter_upwards [(eventually_all_finset F).mpr hh, hf.continuousAt.tendsto.eventually he] with y hy he
  exact he.mpr hy

end ZilberPink.ComplexGerms
