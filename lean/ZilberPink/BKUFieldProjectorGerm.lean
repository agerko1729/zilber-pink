import ZilberPink.ResolutionFace
import ZilberPink.PlotLift
import ZilberPink.ChosenModel
import ZilberPink.SmoothOrbit

/-!
# Testing local containment along plots through a singular point

A lift of an ultrafilter approaching the point lies in the analytic
subset as a germ. Thus it suffices to test a property on plots in
the subset through that point. Smoothness is used on the ambient base.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n} {x : X}

namespace ProjectiveModel

theorem PlotAnalyticSet.near_on_of_plots {S : Set X} (hS : M.PlotAnalyticSet S)
    (hs : M.SmoothOfDim d) {P : X → Prop}
    (h : ∀ k (f : Vec k → X), f 0 = x → M.Plot f → (∀ᶠ t in 𝓝 0, f t ∈ S) → ∀ᶠ t in 𝓝 0, P (f t)) :
    M.Near x (fun y => y ∈ S → P y) := by
  obtain ⟨A⟩ := hs.exists_local_plot x
  obtain ⟨F,ha,he⟩ := hS A.plot
  apply A.near_of_eventually
  suffices hh : ∀ᶠ t in 𝓝[A.g ⁻¹' S] 0, P (A.g t) from eventually_nhdsWithin_iff.mp hh
  apply mem_iff_ultrafilter.mpr
  intro L hL
  have hn : (L : Filter (Vec d)) ≤ 𝓝 0 := hL.trans nhdsWithin_le_nhds
  have hl : ∀ᶠ t in (L : Filter (Vec d)), A.g t ∈ S := hL self_mem_nhdsWithin
  obtain ⟨k,g,_,hg,h₀,hm,ht⟩ := ComplexGerms.exists_punctured_lift hn F ha
  have hz (p) (hp : p ∈ F) : ∀ᶠ t in 𝓝 (0 : Vec k), p (g t) = 0 := by
    rcases ht p hp with hh|hh
    · exact hh
    have hh' : ∀ᶠ t in (L : Filter (Vec d)), p t ≠ 0 :=
      hm (eventually_map.mpr (eventually_nhdsWithin_iff.mpr hh))
    obtain ⟨t,⟨hy,he⟩,hh⟩ := ((hl.and (he.filter_mono hn)).and hh').exists
    exact (hh (he.mp hy p hp)).elim
  have hf : M.Plot (A.g ∘ g) := Plot.comp_at (by simpa only [h₀,zero_add] using A.plot) hg
  have hlim : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h₀] using hg.continuousAt.tendsto
  have hland : ∀ᶠ t in 𝓝 (0 : Vec k), (A.g ∘ g) t ∈ S := by
    filter_upwards [hlim.eventually he,(eventually_all_finite F.finite_toSet).mpr hz] with t he ht
    exact he.mpr ht
  have hv := h k (A.g ∘ g) ((congrArg A.g h₀).trans A.center) hf hland
  exact hm (eventually_map.mpr (hv.filter_mono nhdsWithin_le_nhds))

end ProjectiveModel

/-- At maximal group dimension all local branches satisfy the same
group inclusion in the given marking. -/
theorem Variation.near_markedGroup_of_max_smooth [IrreducibleSpace X] (V : Variation M r)
    (hs : M.Smooth) {i : X} {Y : Subvariety X} (hi : x ∈ V.patch i)
    (hm : V.dimPointLie x = V.data.g Y) :
    M.Near x (fun y => y ∈ (Y : Set X) → y ∈ V.patch i ∧ V.markedGroup i y ⊆ V.markedGroup i x) := by
  apply ProjectiveModel.PlotAnalyticSet.near_on_of_plots (M.chartAnalyticSet_of_isClosed Y.isClosed).plot_analytic hs.2
  intro d f h₀ hf hY
  simpa only [h₀] using V.eventually_markedGroup_subset hf hY (h₀.symm ▸ hi) (h₀.symm ▸ hm)

end
end ZilberPink.Coordinates
