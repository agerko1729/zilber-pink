import ZilberPink.BBTIndexGrowth
import ZilberPink.BBTLegendreDescent
import ZilberPink.ACXGauge

/-!
# Holomorphic descent and extension on a disk mapping onto a neighborhood
-/

namespace ZilberPink.RiemannCover.LineProjection

open Function Set Filter
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω) (x : Ω)

structure Disk where
  u : ℂ → Ω
  center : u 0 = x
  cont : ∀ᶠ z in 𝓝 0, ContinuousAt u z
  covers : map u (𝓝 0) = 𝓝 x
  analytic : AnalyticAt ℂ (B.j ∘ u) 0

namespace Disk
variable {B x} (D : B.Disk x) {f : Ω → ℂ}

theorem map_proj : map (B.j ∘ D.u) (𝓝 0) = 𝓝 (B.j x) := by
  rw [← map_map,D.covers]
  exact le_antisymm (B.proper.continuous.tendsto _) (B.opens.nhds_le _)

theorem punctured : ∀ᶠ t in 𝓝[≠] (0 : ℂ), D.u t ∈ B.good := by
  have h := D.analytic.eventually_eq_or_eventually_ne (analyticAt_const (v := B.j x))
  rcases h with h|h
  · have he : ∀ᶠ t in 𝓝 (B.j x), t = B.j x := D.map_proj ▸ eventually_map.mpr h
    obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono
      (nhdsWithin_le_nhds : 𝓝[≠] (B.j x) ≤ 𝓝 (B.j x)))).exists
    exact (ht he).elim
  have hg : Tendsto (B.j ∘ D.u) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (B.j x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(show Tendsto _ _ _ from D.map_proj.le).mono_left nhdsWithin_le_nhds,h⟩
  exact hg.eventually (Fuchsian.eventually_off B.P _)

theorem analytic_of_controlled (h : B.Controlled f) : AnalyticAt ℂ (f ∘ D.u) 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (h.continuous.continuousAt.comp D.cont.self_of_nhds)
  filter_upwards [D.punctured,nhdsWithin_le_nhds D.cont,nhdsWithin_le_nhds D.analytic.eventually_analyticAt]
    with t ht hc ha
  obtain ⟨g,hg,he⟩ := h.germ _ ht
  exact ((hg.comp_of_eq ha rfl).congr (hc.eventually he.symm)).differentiableAt

theorem germ (hx : x ∈ B.good) (h : AnalyticAt ℂ (f ∘ D.u) 0) : B.Germ f x := by
  classical
  obtain ⟨U,hU,hi⟩ := B.ordinary x hx
  let g := fun t => if h : ∃ y ∈ U, B.j y = t then f h.choose else 0
  have he : f =ᶠ[𝓝 x] g ∘ B.j := by
    filter_upwards [hU] with y hy
    have hh : ∃ z ∈ U, B.j z = B.j y := ⟨y,hy,rfl⟩
    simp only [comp_apply,g,dif_pos hh]
    exact congrArg f (hi hy hh.choose_spec.1 hh.choose_spec.2.symm)
  refine ⟨g,?_,he⟩
  have hh : AnalyticAt ℂ (g ∘ B.j ∘ D.u) 0 :=
    h.congr ((show Tendsto _ _ _ from D.covers.le).eventually he)
  have hm : map (B.j ∘ D.u) (𝓝 0) = 𝓝 ((B.j ∘ D.u) 0) := by rw [comp_apply,D.center,D.map_proj]
  simpa only [comp_apply,D.center] using ComplexGerms.analyticAt_of_comp_open_curve D.analytic hm hh

end Disk
end
end ZilberPink.RiemannCover.LineProjection
