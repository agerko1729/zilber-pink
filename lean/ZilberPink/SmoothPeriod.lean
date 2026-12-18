import ZilberPink.PeriodGerm
import ZilberPink.PeriodSubmersion
import ZilberPink.ProjectiveConnected

/-!
# Generic period rank on a smooth base

A germ bound at any point of an irreducible subvariety restricts
to its dense regular open. It continues along that open, where
the submersion theorem guarantees a point of maximal rank.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X} {x i : X}
    {B : Vec d → Mat r}

/-- The bound is tested on plots at all sufficiently nearby points
of the subvariety. The center itself may be singular. -/
theorem periodBoundGerm_iff_smooth (hs : M.Smooth) (hx : x ∈ (Y : Set X)) (k : ℤ) :
    V.PeriodBoundGerm Y k x ↔ V.data.p Y ≤ k := by
  constructor
  · intro hg
    obtain ⟨D, hD, hn, hreg⟩ := M.generic_immersedPlot Y
    let S := M.value ⁻¹' ((Y : Set X) \ D)
    letI : PreconnectedSpace S := Subtype.preconnectedSpace (M.isPreconnected_diff hD)
    let P := fun z : S => V.PeriodBoundGerm Y k (M.value z)
    have hl : IsLocallyConstant P := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
      obtain ⟨A⟩ := hreg (M.value z) z.property.1 z.property.2
      have ht : ∀ᶠ w in 𝓝 z.val, M.value w ∈ (Y : Set X) →
          (V.PeriodBoundGerm Y k (M.value w) ↔ V.PeriodBoundGerm Y k (M.value z)) :=
        (M.eventually_point_iff (M.value z) _).mpr (V.near_periodBoundGerm_iff A.toLocalPlot k)
      filter_upwards [(continuous_subtype_val.tendsto z).eventually ht] with w hw
      exact propext (hw w.property.1)
    have hcl : M.point x ∈ closure S := (M.closure_diff hD hn).symm ▸ hx
    have hnear := (M.eventually_point_iff x (fun u => V.PeriodBoundGerm Y k (M.value u))).mpr
      (ProjectiveModel.Near.near hg)
    obtain ⟨u, hu, hu'⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hnear).exists
    obtain ⟨y, A, j, C, hy, hyD, hj, hC, hmax⟩ := V.exists_period_submersion hs hD hn
    have hm : P ⟨M.point y, hy, hyD⟩ := by
      rw [hl.apply_eq_of_preconnectedSpace ⟨M.point y, hy, hyD⟩ ⟨u, hu⟩]
      exact hu'
    rw [← hmax]
    exact (V.periodBoundAt_iff_local_rank A.toLocalPlot hj hC).mp (ProjectiveModel.Near.self hm hy)
  · intro hk
    apply M.near_of_forall
    intro y _ s f j C h₀ hf hy hj hC
    exact (V.flagRank_le_period hf hy (h₀.symm ▸ hj) hC).trans hk

/-- On any local parametrization, the period dimension is attained
on a dense open subset of a parameter ball. -/
theorem exists_ball_period_rank_smooth (hs : M.Smooth) (A : M.LocalPlot (Y : Set X) x d)
    (hi : x ∈ V.patch i) (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ Metric.ball (0 : Vec d) ε, (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ V.data.p Y) ∧
      IsOpen {t : Metric.ball (0 : Vec d) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} ∧
      Dense {t : Metric.ball (0 : Vec d) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} :=
  V.exists_ball_rank_of_germ (V.periodBoundGerm_iff_smooth hs (A.center ▸ A.lands.self_of_nhds))
    A hi hb

end ZilberPink.Coordinates.Variation
