import ZilberPink.GenericImmersion
import ZilberPink.ImmersedSource
import ZilberPink.PatchRegularity

/-!
# The source of the ordinary graph comparison

Lift the analytic piece of a complex subvariety to the graph of
the comparison matrix. Both the base and the joint tuple admit
simultaneous generic centers arbitrarily close to the origin.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x s} (D : V.ArithmeticPatch L)
    {Z : Subvariety X} (T : M.ImmersedPlot Z x (Order.height Z).toNat)

/-- Coordinates of the immersed piece in the base chart. The
piece itself may have been constructed in a different chart. -/
noncomputable def coords := M.chart L.j ∘ T.g

private theorem coords_origin : coords (L := L) T 0 = M.chart L.j x := by
  simp only [coords, Function.comp_apply, T.center]

private theorem coords_analytic : AnalyticAt ℂ (coords (L := L) T) 0 := by
  have hj : M.rep (T.g 0) L.j ≠ 0 := by
    rw [T.center]
    simpa only [L.center] using L.chart.self_of_nhds
  exact T.plot.analytic_chart hj

theorem graph_analytic : AnalyticAt ℂ (D.lift ∘ coords (L := L) T) 0 := by
  let w := coords (L := L) T
  have hq : AnalyticAt ℂ (L.q ∘ w) 0 := L.analytic.comp_of_eq (coords_analytic T) (coords_origin T)
  have h₀ : (L.q ∘ w) 0 = 0 := by rw [Function.comp_apply, show w 0 = _ from coords_origin T, L.origin]
  exact FrameTuple.analytic_pack (coords_analytic T) (fun i j => (D.analytic i j).comp_of_eq hq h₀)

/-- Centers where the chart projection is regular on the relation
locus and where the graph of the comparison is a horizontal lift. -/
theorem eventually_lift (hM : M.StableOverAlgebraics) :
    let w := coords (L := L) T
    ∀ᶠ u in 𝓝 0, ∃ (h : D.Shift (L.q (w u))) (hq : AnalyticAt ℂ L.q (w u)),
      let b := D.frameChart h hq
      b.LiftAt T.g (D.lift ∘ w) u ∧
        ∀ d (C : Specialization.Chart (D.lift (w u)) d), b.RegularProjection C := by
  let w := coords (L := L) T
  have hw : Tendsto w (𝓝 0) (𝓝 (M.chart L.j x)) := by
    simpa only [coords_origin] using (coords_analytic (L := L) T).continuousAt.tendsto
  have hv : Tendsto (L.q ∘ w) (𝓝 0) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto.comp hw
  have hs : ∀ᶠ t in 𝓝 0, D.Shift (L.q (w t)) := hv.eventually D.eventually_shift
  have hr : ∀ᶠ t in 𝓝 0, M.rep (T.g t) L.j ≠ 0 ∧ L.g (L.q (w t)) = T.g t := by
    have he := L.recovers
    rw (occs := .pos [1]) [← T.center] at he
    exact (T.plot.eventually_of_near he).mono fun _ ht => ht (Set.mem_univ _)
  filter_upwards [hs, hs.eventually_nhds, hr, hr.eventually_nhds,
    hw.eventually L.analytic.eventually_analyticAt,
    hw.eventually (L.recover_specializes hM)] with u h hh hu hru hq hsp
  refine ⟨h, hq, ⟨rfl, ?_, ?_⟩, ?_⟩
  · filter_upwards [hru] with t ht
    simpa only [frameChart, Function.comp_apply, lift, FrameTuple.base_pack, add_sub_cancel]
      using ht.2
  · filter_upwards [hh] with t ht
    simp only [frameChart, Function.comp_apply, lift, FrameTuple.base_pack, FrameTuple.matrix_pack,
      add_sub_cancel]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.invertible)
  · have hm : w u ∈ M.affinePiece L.j (whole X) := ⟨T.g u, Set.mem_univ _, hu.1, rfl⟩
    exact fun _ C => D.regularProjection h hq C (hsp.mono fun _ he ha => he ha hm)

/-- A generic center with a lifted source and a regular projection.
The center can be chosen in any prescribed neighborhood. -/
theorem frequently_source (hM : M.StableOverAlgebraics) :
    let w := coords (L := L) T
    ∃ᶠ u in 𝓝 0, ∃ (h : D.Shift (L.q (w u))) (hq : AnalyticAt ℂ L.q (w u)),
      let b := D.frameChart h hq
      b.base 0 = T.g u ∧ M.arithmeticClosure {b.base 0} = (hM.envelope Z : Set X) ∧
        Nonempty (b.Source Z) ∧
        ∀ d (C : Specialization.Chart (D.lift (w u)) d), b.RegularProjection C := by
  have he := hM.frequently_generic_immersion (Z := Z) (M.height_lt_top (whole X))
    (T.chart.and T.lands) (T.plot.analytic_chart T.chart.self_of_nhds) T.immersed
    le_rfl (D.graph_analytic T)
  refine (he.and_eventually (D.eventually_lift T hM)).mono ?_
  rintro u ⟨⟨hj, hl, _, hi, ha, he', hg⟩, h, hq, hb, hp⟩
  exact ⟨h, hq, hb.base_center, hb.base_center.symm ▸ he', ⟨hb.source ha hj hl hi hg⟩, hp⟩

end ZilberPink.Coordinates.Variation.ArithmeticPatch
