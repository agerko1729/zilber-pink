import ZilberPink.JointRanks
import ZilberPink.PeriodSubmersion

namespace ZilberPink.Coordinates.Variation

open Filter Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X} {E : Set X}

/-- Combine the dense attainment of the group and orbit maxima with
the open condition of maximal period rank on a regular chart. -/
theorem exists_joint_ranks_of_maxima_near (hs : M.Smooth)
    (hma : ∀ x ∈ (Y : Set X), ∀ P : X → Prop, M.Near x P →
      ∃ y ∈ (Y : Set X), P y ∧ V.dimPointLie y = V.data.g Y ∧ V.pointOrbitRank y = V.data.a Y)
    (he : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E) :
    ∃ x ∈ (Y : Set X), x ∉ E ∧ V.JointRanksAt Y x := by
  obtain ⟨D, hD, hnD, hreg⟩ := M.generic_immersedPlot Y
  have hn' : ¬ (Y : Set X) ⊆ E ∪ D := fun hsub =>
    ((isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2) E D he hD hsub).elim hn hnD
  obtain ⟨x, B, i, F, hx, hv, hi, hF, hmax⟩ :=
    V.exists_period_submersion hs (he.union hD) hn'
  have hr := eventually_flagRank_le V.label hF.analytic hF.flags.self_of_nhds.1
  have hm := V.eventually_marked_local_plot B.toLocalPlot hi hF
  have hp : M.Near x (fun y => y ∈ (Y : Set X) → ∀ m, V.PeriodBoundAt Y m y → V.data.p Y ≤ m) := by
    apply B.toLocalPlot.near_on_of_eventually hx
    filter_upwards [hr, hm] with t ht h
    intro m hb
    rw [← hmax]
    exact (Int.ofNat_le.mpr ht).trans
      (hb _ (fun s => B.g (t + s)) i _ (by simp only [add_zero]) h.1 h.2.1 h.2.2.1 h.2.2.2)
  obtain ⟨y, hy, ⟨hyE, hymax⟩, hg, ha⟩ :=
    hma x hx _ ((M.near_of_isOpen (he.union hD).isOpen_compl hv).and hp)
  refine ⟨y, hy, fun h => hyE (Or.inl h), hg, ha, hreg y hy (fun h => hyE (Or.inr h)), ?_⟩
  intro l P j hj C hC
  exact le_antisymm (V.flagRank_le_period P.plot P.lands (P.center.symm ▸ hj) hC)
    (hymax hy _ ((V.periodBoundAt_iff_local_rank P hj hC).mpr le_rfl))

/-- A connected analytic plot cover suffices for simultaneous
attainment of the three maximal ranks at a regular point. -/
theorem exists_joint_ranks_of_cover (hs : M.Smooth) (hc : AnalyticCover M (Y : Set X))
    (he : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E) :
    ∃ x ∈ (Y : Set X), x ∉ E ∧ V.JointRanksAt Y x := by
  refine V.exists_joint_ranks_of_maxima_near hs ?_ he hn
  intro x hx P hp
  obtain ⟨y, hy, _, hP, _, hg, ha, _⟩ := V.exists_max_group_near hc hx (V.covers x) hp
  exact ⟨y, hy, hP, hg, ha⟩

end ZilberPink.Coordinates.Variation
