import ZilberPink.RegularMaxima
import ZilberPink.SheetDescent

/-!
# Zero period rank on a singular subvariety

On a regular chart the Hodge projectors are constant when
the period rank vanishes. An arc in a single marking enters
such charts away from its initial point. Constancy along the
punctured arc extends to its endpoint by continuity of the
torus operators on the smooth base.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set SplitAnalytic
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {Y Z : Subvariety X} {x y i : X}

private theorem near_torus_eq_of_period_zero (hp : V.data.p Y = 0)
    (A : M.LocalPlot (Y : Set X) x d) (hx : x ∈ (Y : Set X)) (hi : x ∈ V.patch i) :
    M.Near x (fun y => y ∈ (Y : Set X) → y ∈ V.patch i ∧
      torusOperator V.weight V.label (V.H i y) = torusOperator V.weight V.label (V.H i x)) := by
  apply A.near_on_of_eventually hx
  have hi' : A.g 0 ∈ V.patch i := A.center.symm ▸ hi
  have hm := A.plot.eventually_of_near (V.openPatch i _ hi')
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (A.lands.and (hm.and A.plot.eventually_plot))
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) he] with t ht
  have hh := V.projector_eq_of_period_zero hp Metric.isOpen_ball
    (Metric.isConnected_ball he).isPreconnected (fun _ h => (hb h).1)
    (fun _ h => (hb h).2.1) (fun _ h => (hb h).2.2) ht (Metric.mem_ball_self he)
  rw [A.center] at hh
  refine ⟨(hb ht).2.1, funext fun z => ?_⟩
  let s := fun p : ℤ => z ^ p * (star z) ^ (V.weight - p)
  change op V.label (V.H i (A.g t)) s = op V.label (V.H i x) s
  ext k l
  rw [op_eq_sum, op_eq_sum]
  simp only [hh]

omit [IrreducibleSpace X] in
private theorem dim_eq_of_torus_eq (hx : x ∈ V.patch i) (hy : y ∈ V.patch i)
    (he : torusOperator V.weight V.label (V.H i x) = torusOperator V.weight V.label (V.H i y)) :
    V.dimPointLie x = V.dimPointLie y := by
  have hg : V.markedGroup i x = V.markedGroup i y := by
    simp only [markedGroup, pointGroup, hodgeTorus_eq_range _ _ _ (V.polarized i x hx).basis,
      hodgeTorus_eq_range _ _ _ (V.polarized i y hy).basis, he]
  exact le_antisymm (V.rank_le_of_marked_subset hx hy hg.le).1
    (V.rank_le_of_marked_subset hy hx hg.ge).1

/-- Every point realizes the maximal group dimension at period
rank zero, including singular points of the subvariety. -/
theorem dimPointLie_eq_of_period_zero_smooth (hs : M.Smooth) (hp : V.data.p Y = 0)
    (hx : x ∈ (Y : Set X)) : V.dimPointLie x = V.data.g Y := by
  obtain ⟨E, hE, hn, hreg⟩ := M.generic_immersedPlot Y
  have hi := V.covers x
  obtain ⟨u, hu, hu₀, hh⟩ := M.exists_arc_diff hE hn hx (V.openPatch x x hi)
  let T := Ioc (0 : ℝ) 1
  let F := fun y => torusOperator V.weight V.label (V.H x y)
  have hnear (t : ℝ) (ht : t ∈ T) : M.Near (u t)
      (fun y => y ∈ (Y : Set X) → y ∈ V.patch x ∧ F y = F (u t)) := by
    obtain ⟨A⟩ := hreg _ (hh t ht).2.1 (hh t ht).2.2
    exact V.near_torus_eq_of_period_zero hp A.toLocalPlot (hh t ht).2.1 (hh t ht).1
  have h₁ : (1 : ℝ) ∈ T := ⟨zero_lt_one, le_rfl⟩
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ht : ContinuousOn (M.point ∘ u) T := hu.mono Ioc_subset_Icc_self
  have : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioc
  have hloc : IsLocallyConstant (fun t : T => F (u t)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    have he : ∀ᶠ w in 𝓝 (M.point (u t)), M.value w ∈ (Y : Set X) →
        M.value w ∈ V.patch x ∧ F (M.value w) = F (u t) :=
      (M.eventually_point_iff _ _).mpr (hnear t t.property)
    filter_upwards [(ht.restrict.tendsto t).eventually he] with v hv
    exact (hv (hh v v.property).2.1).2
  have hconst (t : ℝ) (ht : t ∈ T) : F (u t) = F (u 1) :=
    hloc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨1, h₁⟩
  have hstart : F x = F (u 1) := by
    funext z k l
    have hc : ContinuousWithinAt (fun t => F (u t) z k l) T 0 :=
      (V.continuousAt_torusOperator hs (hu₀.symm ▸ hi) z k l).tendsto.comp
        ((hu 0 h₀).mono Ioc_subset_Icc_self)
    have ha : MapsTo (fun t => F (u t) z k l) T {F (u 1) z k l} := by
      intro t ht
      change F (u t) z k l = F (u 1) z k l
      rw [hconst t ht]
    have hcl : (0 : ℝ) ∈ closure T := by simpa only [T, closure_Ioc zero_ne_one] using h₀
    have h := hc.mem_closure hcl ha
    simpa only [closure_singleton, mem_singleton_iff, hu₀] using h
  obtain ⟨y, hy, hm, hg, _⟩ := V.exists_maxima_near hs (hh 1 h₁).2.1 (hnear 1 h₁)
  exact (V.dim_eq_of_torus_eq hi (hm hy).1 (hstart.trans (hm hy).2.symm)).trans hg

/-- Only the ambient base is assumed smooth. -/
theorem group_eq_of_period_zero_smooth (hs : M.Smooth) (hp : V.data.p Y = 0)
    (hle : Z ≤ Y) : V.data.g Z = V.data.g Y := by
  obtain ⟨x, hx, he⟩ := (V.group_isGreatest Z).1
  exact he.symm.trans (V.dimPointLie_eq_of_period_zero_smooth hs hp (hle hx))

end ZilberPink.Coordinates.Variation
