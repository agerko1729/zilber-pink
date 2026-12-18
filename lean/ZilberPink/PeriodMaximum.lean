import ZilberPink.ConstantRank
import ZilberPink.FlagRankSemicontinuity
import ZilberPink.PeriodSource

/-!
# Comparing the ranks of a flag and a base plot

At a local maximum of the rank of the base plot in affine
coordinates, the constant rank theorem gives a section. Replacing
each parameter by the value of the section leaves its base point
unchanged. The original frame and its pullback therefore give
identical filtrations. This comparison works on singular bases.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {f : Vec d → X} {j : Fin n} {a : Fin r → ℤ} {H : X → Mat r} {B : Vec d → Mat r}

private theorem same_point_of_chart {x y : X} (hx : M.rep x j ≠ 0) (hy : M.rep y j ≠ 0)
    (h : M.chart j x = M.chart j y) : x = y := by
  apply M.injective x y _ (div_ne_zero hx hy)
  funext i
  change M.rep x i = M.rep x j / M.rep y j * M.rep y i
  rw [div_mul_eq_mul_div, eq_div_iff hy, mul_comm (M.rep x j)]
  exact (div_eq_div_iff hx hy).mp (congrFun h i)

/-- At a local maximum of the base rank every direction killed by
the base chart derivative is killed by the flag derivative. -/
theorem ker_le_flag_ker_of_max_rank
    (hj : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (f t) j ≠ 0)
    (hf : AnalyticAt ℂ (M.chart j ∘ f) 0)
    (hb : ∀ i l, AnalyticAt ℂ (fun t => B t i l) 0) (h₀ : (B 0).det ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ p, step a (B t) p = step a (H (f t)) p)
    (hr : ∀ᶠ t in 𝓝 (0 : Vec d), finrank ℂ (fderiv ℂ (M.chart j ∘ f) t).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ (M.chart j ∘ f) 0).toLinearMap.range) :
    (fderiv ℂ (M.chart j ∘ f) 0).toLinearMap.ker ≤ (flagDerivative a B).ker := by
  let F := M.chart j ∘ f
  obtain ⟨P, g, hg, hx, _, hh⟩ := ConstantRank.exists_slice hf hr
  let q := g ∘ P ∘ F
  have hpF : AnalyticAt ℂ (P ∘ F) 0 := (P.analyticAt _).comp hf
  have hq : AnalyticAt ℂ q 0 := hg.comp_of_eq hpF rfl
  have hq₀ : q 0 = 0 := hx
  have ht : Tendsto q (𝓝 0) (𝓝 0) := by simpa only [hq₀] using hq.continuousAt.tendsto
  have hsame : ∀ᶠ t in 𝓝 (0 : Vec d), f t = f (q t) := by
    filter_upwards [hj, ht.eventually hj, hh] with t hjt hjq hft
    exact same_point_of_chart hjt hjq hft
  have hc (i l) : AnalyticAt ℂ (fun t => (B ∘ q) t i l) 0 := (hb i l).comp_of_eq hq hq₀
  have hc₀ : ((B ∘ q) 0).det ≠ 0 := by simpa only [Function.comp_apply, hq₀] using h₀
  have hk : flagKernel a B = flagKernel a (B ∘ q) := by
    apply flagKernel_eq hb h₀ hc hc₀
    filter_upwards [he, ht.eventually he, hsame] with t he₁ he₂ hs p
    rw [he₁ p, hs]
    exact (he₂ p).symm
  intro v hv
  change fderiv ℂ F 0 v = 0 at hv
  have hvq : fderiv ℂ q 0 v = 0 := by
    have hgP : AnalyticAt ℂ (g ∘ P) (F 0) := hg.comp (P.analyticAt _)
    change fderiv ℂ ((g ∘ P) ∘ F) 0 v = 0
    rw [fderiv_comp 0 hgP.differentiableAt hf.differentiableAt, ContinuousLinearMap.comp_apply,
      hv, map_zero]
  have hbq : tangent (B ∘ q) v = 0 := by
    ext i l
    change fderiv ℂ ((fun t => B t i l) ∘ q) 0 v = 0
    have hd : DifferentiableAt ℂ (fun t => B t i l) (q 0) := by
      rw [hq₀]
      exact (hb i l).differentiableAt
    rw [fderiv_comp 0 hd hq.differentiableAt, ContinuousLinearMap.comp_apply, hvq, map_zero]
  rw [LinearMap.mem_ker, flagDerivative_eq_zero_iff h₀, hk, ← flagDerivative_eq_zero_iff hc₀]
  funext ij
  change (((B ∘ q) 0)⁻¹ * tangent (B ∘ q) v) ij.val.1 ij.val.2 = 0
  rw [hbq, mul_zero]
  rfl

/-- Local maxima of a bounded natural-valued function occur
arbitrarily close to every point. -/
private theorem frequently_local_max {R : Vec d → ℕ} {b : ℕ} (hR : ∀ t, R t ≤ b) :
    ∃ᶠ u in 𝓝 (0 : Vec d), ∀ᶠ t in 𝓝 u, R t ≤ R u := by
  classical
  intro h
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp h
  let P := fun k => ∃ t ∈ U, R t = k
  have h₀ : P (R 0) := ⟨0, hu, rfl⟩
  obtain ⟨u, hu, he⟩ := Nat.findGreatest_spec (hR 0) h₀
  apply hU hu
  filter_upwards [ho.mem_nhds hu] with t ht
  rw [he]
  exact Nat.le_findGreatest (hR t) (show P (R t) from ⟨t, ht, rfl⟩)

/-- The rank of the flag derivative at the center is bounded by the
rank of the base chart derivative at arbitrarily close parameters. -/
theorem frequently_flagRank_le_chart_rank
    (hj : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (f t) j ≠ 0)
    (hf : AnalyticAt ℂ (M.chart j ∘ f) 0)
    (hb : ∀ i l, AnalyticAt ℂ (fun t => B t i l) 0)
    (he : ∀ᶠ t in 𝓝 (0 : Vec d), (B t).det ≠ 0 ∧ ∀ p, step a (B t) p = step a (H (f t)) p) :
    ∃ᶠ u in 𝓝 (0 : Vec d),
      flagRank a B ≤ finrank ℂ (fderiv ℂ (M.chart j ∘ f) u).toLinearMap.range := by
  let F := M.chart j ∘ f
  let R := fun u => finrank ℂ (fderiv ℂ F u).toLinearMap.range
  have hR (u : Vec d) : R u ≤ finrank ℂ (Vec n) := (fderiv ℂ F u).toLinearMap.range.finrank_le
  have hB : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ i l, AnalyticAt ℂ (fun s => B s i l) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun l => (hb i l).eventually_analyticAt
  have hlow := eventually_flagRank_le a hb he.self_of_nhds.1
  have hnear := (hj.and he).eventually_nhds
  refine ((frequently_local_max hR).and_eventually
    (hnear.and (hf.eventually_analyticAt.and (hB.and hlow)))).mono ?_
  rintro u ⟨hm, hn, hfu, hbu, hl⟩
  let s := fun t : Vec d => u + t
  have hs : AnalyticAt ℂ s 0 := analyticAt_const.fun_add analyticAt_id
  have hs₀ : s 0 = u := add_zero u
  have ht : Tendsto s (𝓝 0) (𝓝 u) := by simpa only [hs₀] using hs.continuousAt.tendsto
  have hd (t : Vec d) : fderiv ℂ (M.chart j ∘ (f ∘ s)) t = fderiv ℂ F (s t) :=
    fderiv_comp_add_left (𝕜 := ℂ) (f := F) (x := t) u
  have hh := ht.eventually hn
  have hr : ∀ᶠ t in 𝓝 (0 : Vec d),
      finrank ℂ (fderiv ℂ (M.chart j ∘ (f ∘ s)) t).toLinearMap.range ≤
        finrank ℂ (fderiv ℂ (M.chart j ∘ (f ∘ s)) 0).toLinearMap.range := by
    filter_upwards [ht.eventually hm] with t h
    rw [hd, hd, hs₀]
    exact h
  have hk := ker_le_flag_ker_of_max_rank (f := f ∘ s) (B := B ∘ s) (H := H)
    (hh.mono fun _ h => h.1) (hfu.comp_of_eq hs hs₀) (fun i l => (hbu i l).comp_of_eq hs hs₀)
    hh.self_of_nhds.2.1 (hh.mono fun _ h => h.2.2) hr
  rw [hd, hs₀] at hk
  have hk' := Submodule.finrank_mono hk
  have h₁ := (fderiv ℂ F u).toLinearMap.finrank_range_add_finrank_ker
  have h₂ := (flagDerivative a (B ∘ s)).finrank_range_add_finrank_ker
  change flagRank a B ≤ finrank ℂ (flagDerivative a (B ∘ s)).range at hl
  change flagRank a B ≤ finrank ℂ (fderiv ℂ F u).toLinearMap.range
  omega

end ZilberPink.Coordinates
