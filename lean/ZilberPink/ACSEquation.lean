import ZilberPink.RankOneCurve

/-!
# A single equation on a holomorphic image germ of rank at most one

All local equations can vanish on the image germ. Otherwise
one of them already isolates the central intersection by
restriction to an analytic curve with the same image germ.
-/

namespace ZilberPink.ComplexGerms

open Filter Coordinates Module
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {d : ℕ} {S : Set E} {f : Vec d → E}

theorem exists_equation_of_rank_le_one (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ 1)
    (hS : ZerosAt S (f 0)) (h₀ : f 0 ∈ S) :
    ∃ b : E → ℂ, AnalyticAt ℂ b (f 0) ∧ ∀ᶠ t in 𝓝 0, f t ∈ S ↔ b (f t) = 0 := by
  by_cases he : ∀ᶠ t in 𝓝 0, f t ∈ S
  · exact ⟨fun _ => 0,analyticAt_const,he.mono fun _ h => iff_of_true h rfl⟩
  have hn : ∃ᶠ t in 𝓝 0, f t ≠ f 0 :=
    (not_eventually.mp he).mono fun _ h he => h (he.symm ▸ h₀)
  obtain ⟨c,hc,hc₀,_,hm⟩ := exists_curve_of_rank_le_one hf hr hn
  obtain ⟨F,hF,hf'⟩ := hS
  have hex : ∃ b ∈ F, ¬ ∀ᶠ z in 𝓝 0, b (c z) = 0 := by
    by_contra! h
    apply he
    change S ∈ Filter.map f (𝓝 0)
    rw [← hm]
    have ht : Tendsto c (𝓝 0) (𝓝 (f 0)) := by simpa only [hc₀] using hc.continuousAt.tendsto
    exact ((ht.eventually hf').and ((eventually_all_finset F).mpr h)).mono fun _ h => h.1.mpr h.2
  obtain ⟨b,hb,hn⟩ := hex
  have hz := ((hF b hb).comp_of_eq hc hc₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  have hback : ∀ᶠ t in 𝓝 0, b (f t) = 0 → f t ∈ S := by
    change {u | b u = 0 → u ∈ S} ∈ Filter.map f (𝓝 0)
    rw [← hm]
    change ∀ᶠ z in 𝓝 0, b (c z) = 0 → c z ∈ S
    filter_upwards [eventually_nhdsWithin_iff.mp hz] with z hz hbz
    by_cases he : z = 0
    · rwa [he,hc₀]
    exact (hz he hbz).elim
  refine ⟨b,hF b hb,?_⟩
  filter_upwards [hf.continuousAt.tendsto.eventually hf',hback] with t ht hb'
  exact ⟨fun h => ht.mp h b hb,hb'⟩

end ZilberPink.ComplexGerms
