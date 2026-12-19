import ZilberPink.ExtensionGeometryVariation
import ZilberPink.ABUPresentation

/-!
# Removing a boundary for holomorphic functions on a smooth model
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set HorizontalExtension ComplexGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d k : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U} {f : X → Vec k}

theorem GermAnalytic.of_restrictOpen {x : U}
    (h : (M.restrictOpen ho).GermAnalytic (f ∘ Subtype.val) x) : M.GermAnalytic f x.val := by
  obtain ⟨j,hj,g,hg,l,hl,P,hP,he⟩ := h
  refine ⟨j,hj,g,hg,?_⟩
  have hp : M.Near x.val (fun y => y ∈ U → f y = g (M.chart j y)) :=
    ⟨l,hl,P,hP,fun y h h' hy => he ⟨y,hy⟩ h h'⟩
  exact (hp.and (M.near_of_isOpen ho x.property)).mono fun _ h => h.1 h.2

theorem germAnalytic_of_open [IrreducibleSpace X] (hs : M.Smooth) (ho : IsOpen U) (hn : U.Nonempty)
    {x : X} (h : M.Near x (fun y => ContinuousAt (f ∘ M.value) (M.point y) ∧
      (y ∈ U → M.GermAnalytic f y))) : M.GermAnalytic f x := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  apply GermAnalytic.of_plot A
  have he := (A.plot.eventually_of_near (A.center.symm ▸ h)).and A.plot.eventually_plot
  have hc : ∀ᶠ t in 𝓝 0, ContinuousAt (f ∘ A.g) t := by
    filter_upwards [he] with t ht
    have hsub : ContinuousAt (fun z => z-t) t := continuousAt_id.sub continuousAt_const
    have hg : ContinuousAt (M.point ∘ A.g) t := by
      simpa only [Function.comp_def,add_sub_cancel] using ht.2.continuousAt_point.comp_of_eq hsub (sub_self t)
    exact ht.1.1.comp_of_eq hg rfl
  have ha : ∀ᶠ t in generic 0, AnalyticAt ℂ (f ∘ A.g) t := by
    filter_upwards [generic_plot A ho hn,he.filter_mono generic_le_nhds] with t hu ht
    have hg := (show M.GermAnalytic f (A.g (t+0)) by rw [add_zero]; exact ht.1.2 hu).plot ht.2
    have hsub : AnalyticAt ℂ (fun z => z-t) t := analyticAt_id.sub analyticAt_const
    simpa only [Function.comp_def,add_sub_cancel] using hg.comp_of_eq hsub (sub_self t)
  exact analyticAt_pi_iff.mpr fun i => analyticAt_of_generic (ha.mono fun _ h => analyticAt_pi_iff.mp h i)
    (hc.mono fun _ h => continuousAt_pi.mp h i)

theorem LocalPlot.exists_restrictOpen {x : U} (A : M.LocalPlot univ x.val d) (ho : IsOpen U) :
    ∃ L : (M.restrictOpen ho).LocalPlot univ x d, Subtype.val ∘ L.g =ᶠ[𝓝 0] A.g := by
  classical
  let g := fun t => if h : A.g t ∈ U then ⟨A.g t,h⟩ else x
  have he (t) (h : A.g t ∈ U) : (g t).val = A.g t := by rw [show g t = ⟨_,h⟩ from dif_pos h]
  have hh : Subtype.val ∘ g =ᶠ[𝓝 0] A.g :=
    (A.plot.eventually_of_near (A.center.symm ▸ M.near_of_isOpen ho x.property)).mono he
  have hp : (M.restrictOpen ho).Plot g := by
    obtain ⟨j,hj,hg⟩ := A.plot
    refine ⟨j,(hj.and hh).mono fun t h => ?_,hg.congr (hh.mono fun _ h => congrArg (M.chart j) h.symm)⟩
    change M.rep ((Subtype.val ∘ g) t) j ≠ 0
    rw [h.2]
    exact h.1
  let L : (M.restrictOpen ho).LocalPlot univ x d :=
    { j := A.j
      g := g
      q := A.q
      plot := hp
      center := Subtype.ext (hh.self_of_nhds.trans A.center)
      lands := .of_forall fun _ => mem_univ _
      analytic := A.analytic
      origin := A.origin
      recovers := by
        apply ((M.sameCoordinates_restrictOpen ho).regular.preimage_near A.recovers).mono
        intro y hy _
        obtain ⟨hj,heq⟩ := hy (mem_univ _)
        exact ⟨hj,Subtype.ext ((he _ (heq.symm ▸ y.property)).trans heq)⟩ }
  exact ⟨L,hh⟩

end ZilberPink.Coordinates.ProjectiveModel
