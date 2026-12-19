import ZilberPink.ExtensionGeometryFrame
import ZilberPink.ExtensionGeometryPlot

/-!
# Several-variable extension in a flat marking

The original splitting is retained on the Zariski open.
At each omitted point choose a basis of the limiting
splitting. Its projections are continuous and its
filtration satisfies the plot conditions.
-/

namespace ZilberPink.Coordinates.HorizontalExtension

open PuncturedLine Filter Set ComplexGerms ProjectiveModel
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : X → Mat r} {x : X} {U W : Set X}

theorem dense_points (M : ProjectiveModel X n) (ho : IsOpen U) (hn : U.Nonempty) : Dense (M.value ⁻¹' U) := by
  intro x
  apply mem_closure_iff_frequently.mpr
  by_contra! hh
  obtain ⟨_,h,h'⟩ := M.exists_in_open_near ho hn ((M.eventually_point_iff (M.value x) _).mp hh)
  exact h' h

theorem continuous_parts (hs : M.Smooth) (h : M.Near x (PlotHodgeAt M w a Q H)) :
    ContinuousAt (fun y => parts a (H (M.value y))) (M.point x) := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hm := ((P.plot.eventually_of_near (P.center.symm ▸ h)).and P.plot.eventually_plot).mono
    fun _ ht => ht.1.shift ht.2
  have hc := continuousAt_parts hm
  intro S hS
  apply (M.eventually_point_iff x _).mpr
  apply P.near_of_eventually
  exact hc (by simpa only [Function.comp_apply,P.center] using hS)

theorem exists_marked_extension (hs : M.Smooth) (ho : IsOpen U) (hn : U.Nonempty)
    (hW : IsOpen (M.value ⁻¹' W)) (h : ∀ x ∈ W, x ∈ U → PlotHodgeAt M w a Q H x) :
    ∃ G : X → Mat r, EqOn G H U ∧ ∀ x ∈ W, PlotHodgeAt M w a Q G x := by
  classical
  have he (x : X) (hx : x ∈ W) : ∃ B, Polarized w a Q B ∧
      Tendsto (fun y => parts a (H (M.value y))) (𝓝[M.value ⁻¹' U] (M.point x)) (𝓝 (parts a B)) := by
    obtain ⟨P⟩ := hs.2.exists_local_plot x
    exact exists_plot_limit P ho hn (((M.isOpen_points_iff _).mp hW _ hx).mono h)
  let G := fun x => if h : x ∈ W ∧ x ∉ U then (he x h.1).choose else H x
  have hG : EqOn G H U := fun x hx => dif_neg fun h => h.2 hx
  have ht (x : X) (hx : x ∈ W) : Polarized w a Q (G x) ∧
      Tendsto (fun y => parts a (H (M.value y))) (𝓝[M.value ⁻¹' U] (M.point x)) (𝓝 (parts a (G x))) := by
    by_cases hu : x ∈ U
    · rw [hG hu]
      have hh := (((M.isOpen_points_iff _).mp hW x hx).and (M.near_of_isOpen ho hu)).mono fun _ hy => h _ hy.1 hy.2
      exact ⟨(h x hx hu).1,(continuous_parts hs hh).continuousWithinAt⟩
    rw [show G x = _ from dif_pos (And.intro hx hu)]
    exact (he x hx).choose_spec
  have hc (x : X) (hx : x ∈ W) : ContinuousAt (fun y => parts a (G (M.value y))) (M.point x) := by
    intro S hS
    obtain ⟨D,hD,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hS
    have hh := eventually_nhdsWithin_iff.mp ((ht x hx).2.eventually hD)
    change ∀ᶠ y in 𝓝 (M.point x), parts a (G (M.value y)) ∈ S
    filter_upwards [hW.eventually_mem (show M.point x ∈ M.value ⁻¹' W from hx),hh.eventually_nhds] with y hy hh
    haveI := mem_closure_iff_nhdsWithin_neBot.mp (dense_points M ho hn (M.point (M.value y)))
    exact hsub (hcl.mem_of_tendsto (ht (M.value y) hy).2 (eventually_nhdsWithin_iff.mpr hh))
  refine ⟨G,hG,fun x hx => ?_⟩
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have hv := P.plot.eventually_of_near (P.center.symm ▸ (M.isOpen_points_iff _).mp hW x hx)
  have hp : ∀ᶠ y in 𝓝 0, Polarized w a Q ((G ∘ P.g) y) := hv.mono fun _ h => (ht _ h).1
  have hcont : ∀ᶠ y in 𝓝 0, ContinuousAt (fun t => parts a ((G ∘ P.g) t)) y := by
    filter_upwards [hv,P.plot.eventually_plot] with y hy hplot
    have hm : ContinuousAt (M.point ∘ P.g) y := by
      have he : ContinuousAt (fun t => t-y) y := continuousAt_id.sub continuousAt_const
      simpa only [Function.comp_def,add_sub_cancel] using hplot.continuousAt_point.comp_of_eq he (sub_self y)
    exact (hc (P.g y) hy).comp_of_eq hm rfl
  have hg : ∀ᶠ y in generic 0, MarkedAt w a Q (G ∘ P.g) y := by
    filter_upwards [generic_plot P ho hn,hv.filter_mono generic_le_nhds,
      P.plot.eventually_plot.filter_mono generic_le_nhds] with y hu hy hh
    obtain ⟨_,F,hF⟩ := (h _ hy hu).shift hh
    refine ⟨(ht _ hy).1,F,hF.analytic,?_,hF.horizontal⟩
    filter_upwards [hF.flags,hh.eventually_of_near (M.near_of_isOpen ho (by simpa using hu))] with t ht hu
    simpa only [Function.comp_apply,hG hu] using ht
  obtain ⟨F,hF⟩ := frame_of_generic hg hp hcont
  exact plotHodgeAt_of_local P (ht x hx).1 hF

end ZilberPink.Coordinates.HorizontalExtension
