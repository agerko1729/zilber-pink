import ZilberPink.AnalyticSections
import ZilberPink.CountableModelCharts

/-!
# Local lifts of plots with values in a holomorphic image

A section is needed only near some parameter in each open ball.
Baire's theorem finds a compact part of the image whose preimage
contains a neighborhood of such a parameter. No lifting at a
prescribed parameter, or through a prescribed preimage, is claimed.
-/

namespace ZilberPink.Coordinates

open Filter Set Metric
open scoped Topology

variable {k d n : ℕ}

theorem lift_in_sections {ι : Type} [Countable ι] {d : ι → ℕ}
    {F : (i : ι) → Vec (d i) → Vec n} {U : (i : ι) → Set (Vec (d i))}
    (hF : ∀ i, SectionCover (F i) (U i) (F i '' U i))
    {g : Vec k → Vec n} {W : Set (Vec k)} (ho : IsOpen W) (hn : W.Nonempty)
    (hg : AnalyticOnNhd ℂ g W) (hu : MapsTo g W (⋃ i, F i '' U i)) :
    ∃ t ∈ W, ∃ (i : ι) (q : Vec k → Vec (d i)), AnalyticAt ℂ q t ∧
      ∀ᶠ u in 𝓝 t, q u ∈ U i ∧ F i (q u) = g u := by
  choose C hc hs he using hF
  letI (i : ι) : Countable (C i) := (hc i).to_subtype
  letI : Nonempty W := hn.to_subtype
  letI : BaireSpace W := ho.baireSpace
  let V (a : Σ i, C i) := {t : W | g t.val ∈ a.2.val.2}
  have hV (a : Σ i, C i) : IsClosed (V a) :=
    (hs _ _ a.2.property).1.isClosed.preimage hg.continuousOn.restrict
  have hm : ⋃ a, V a = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu t.property)
    obtain ⟨c, hci, hct⟩ := mem_iUnion₂.mp (he i hi)
    exact mem_iUnion.mpr ⟨⟨i, c, hci⟩, hct⟩
  obtain ⟨⟨i, c⟩, t, ht⟩ := nonempty_interior_of_iUnion_of_closed hV hm
  obtain ⟨_, ha, hU, hEq⟩ := hs i c.val c.property
  have hk : ∀ᶠ u in 𝓝 t.val, g u ∈ c.val.2 := by
    have hh := (ho.isOpenMap_subtype_val _ isOpen_interior).mem_nhds
      (show t.val ∈ Subtype.val '' interior (V ⟨i, c⟩) from ⟨t, ht, rfl⟩)
    filter_upwards [hh] with u hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact (show v ∈ V ⟨i, c⟩ from interior_subset hv)
  exact ⟨t, t.property, i, c.val.1 ∘ g, (ha _ hk.self_of_nhds).comp (hg _ t.property),
    hk.mono fun u hu => ⟨hU hu, hEq _ hu⟩⟩

namespace ProjectiveModel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {f : Y → X}

theorem Plot.comp_at {a : Vec d → Y} {q : Vec k → Vec d}
    (h : N.Plot (fun s => a (q 0 + s))) (hq : AnalyticAt ℂ q 0) :
    N.Plot (a ∘ q) := by
  obtain ⟨j, hj, ha⟩ := h
  let p := fun t => q t - q 0
  have hp : AnalyticAt ℂ p 0 := hq.sub analyticAt_const
  have he : p 0 = 0 := sub_self _
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa [he] using hp.continuousAt.tendsto
  refine ⟨j, ?_, ?_⟩
  · simpa [p] using ht.eventually hj
  · simpa [Function.comp_def, p] using ha.comp_of_eq hp he

/-- A germ in the image of a smooth model lifts around parameters
arbitrarily close to its center, possibly different from the center. -/
theorem frequently_plot_lift (hs : N.SmoothOfDim d) (hf : N.PreservesPlots M f)
    {g : Vec k → X} (hg : M.Plot g) (hu : ∀ᶠ t in 𝓝 0, g t ∈ range f) :
    ∃ᶠ t in 𝓝 0, ∃ a : Vec k → Y, N.Plot a ∧ (f ∘ a) =ᶠ[𝓝 0] (fun s => g (t + s)) := by
  obtain ⟨j, hj, ha⟩ := hg
  obtain ⟨C, hc, hC, he⟩ := countable_source_charts hs hf j
  letI := hc.to_subtype
  let F (c : C) := M.chart j ∘ f ∘ c.val.1
  let U (c : C) := c.val.2
  have hF (c : C) : SectionCover (F c) (U c) (F c '' U c) :=
    analytic_sectionCover (hC _ c.property).1 (hC _ c.property).2.1
  intro hn
  obtain ⟨ε, heps, hw⟩ := Metric.mem_nhds_iff.mp (hj.and (hu.and (ha.eventually_analyticAt.and hn)))
  let W := ball (0 : Vec k) ε
  have hm : MapsTo (M.chart j ∘ g) W (⋃ c, F c '' U c) := by
    intro t ht
    obtain ⟨y, hy⟩ := (hw ht).2.1
    have hyj : M.rep (f y) j ≠ 0 := hy ▸ (hw ht).1
    obtain ⟨c, hci, v, hv, hcv⟩ := mem_iUnion₂.mp (he hyj)
    exact mem_iUnion.mpr ⟨⟨c, hci⟩, v, hv, congrArg (M.chart j) ((congrArg f hcv).trans hy)⟩
  obtain ⟨t, ht, c, q, hq, hq'⟩ := lift_in_sections hF isOpen_ball
    ⟨0, mem_ball_self heps⟩ (fun _ hu => (hw hu).2.2.1) hm
  have hp := (hC _ c.property).2.2
  let b := fun s => t + s
  have hb : AnalyticAt ℂ b 0 := analyticAt_const.add analyticAt_id
  have hz : b 0 = t := add_zero t
  have hbt : Tendsto b (𝓝 0) (𝓝 t) := by simpa only [hz] using hb.continuousAt.tendsto
  have hq₀ : (q ∘ b) 0 ∈ U c := by rw [Function.comp_apply, hz]; exact hq'.self_of_nhds.1
  apply (hw ht).2.2.2
  refine ⟨c.val.1 ∘ (q ∘ b), Plot.comp_at (hp _ hq₀).1 (hq.comp_of_eq hb hz), ?_⟩
  filter_upwards [hbt.eventually hq', hbt.eventually (isOpen_ball.mem_nhds ht)] with s hqv hv
  exact eq_of_chart_eq (hp _ hqv.1).2 (hw hv).1 hqv.2

end ProjectiveModel

end ZilberPink.Coordinates
