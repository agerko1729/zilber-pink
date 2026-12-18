import ZilberPink.CompactCurve
import ZilberPink.FlatFlag
import ZilberPink.HodgeLocus

/-!
# Zero period dimension with closed transported loci

A classical neighborhood on the smooth base is Zariski dense.
At period dimension zero a whole classical neighborhood transports
into the point group at its center. If transported loci are Zariski
closed, the resulting bound on point-group dimension holds everywhere.
This argument works in any dimension without an analytic cover.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n}

/-- Every classical neighborhood on the smooth base is Zariski dense.
Its coordinate projection covers a neighborhood in full dimension. -/
theorem ProjectiveModel.Smooth.eq_univ_of_near (hs : M.Smooth) {A : Set X} {x : X}
    (hc : IsClosed A) (hn : M.Near x (· ∈ A)) : A = Set.univ := by
  letI := M.t1
  letI := M.noetherian
  obtain ⟨j, hj, idx, s, ha, he, hnear⟩ := hs.2 x
  let D := {y | M.rep y j ≠ 0}
  let G := fun y => M.chart j y ∘ idx
  have h0 : s (G x) = M.chart j x := hnear.self.2
  obtain ⟨U, hU, hu⟩ := hn.in_chart hj
  have ht : Tendsto s (𝓝 (G x)) (𝓝 (M.chart j x)) := by
    rw [← h0]
    exact ha.continuousAt
  have hv : G '' (A ∩ D) ∈ 𝓝 (G x) := by
    filter_upwards [he, ht.eventually hU] with t h h'
    obtain ⟨hpr, y, hy, hy'⟩ := h
    refine ⟨y, ⟨hu y hy (hy'.symm ▸ h'), hy⟩, ?_⟩
    change M.chart j y ∘ idx = t
    rwa [hy']
  have hl (i) (a : ℂ) : ∃ H : Set X, IsClosed H ∧ ∀ y ∈ D, y ∈ H ↔ G y i = a :=
    M.exists_closed_level j (LinearMap.proj (idx i)) a
  obtain ⟨Z, hZ, _, hd⟩ := ProjectiveModel.exists_subvariety_of_projection hs.1 hc G hl hv
  have hwhole : Z = whole X := by
    by_contra h
    exact (not_lt_of_ge hd) (sdim_strictMono hs.1 (lt_of_le_of_ne (le_whole Z) h))
  rw [hwhole] at hZ
  exact Set.univ_subset_iff.mp hZ

namespace Variation

variable (V : Variation M r)

/-- At period dimension zero, the transported locus of a point is
the whole base as soon as that particular locus is Zariski closed. -/
theorem transported_univ_of_period_zero (hs : M.Smooth) (hp : V.data.p (whole X) = 0)
    {i x : X} (hx : x ∈ V.patch i) (hc : IsClosed (V.transported i (V.markedGroup i x))) :
    V.transported i (V.markedGroup i x) = Set.univ := by
  apply hs.eq_univ_of_near hc (x := x)
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  apply P.near_of_eventually
  have h₀ : P.g 0 ∈ V.patch i := P.center.symm ▸ hx
  have hf := V.eventually_step_eq_of_period_zero hp P.plot P.lands h₀
  filter_upwards [P.plot.eventually_of_near (V.openPatch i _ h₀), hf] with t ht h
  rw [P.center] at h
  exact V.orbit_le_transported hx (V.fiber_le_orbit hx ⟨ht, fun p => (h p).symm⟩)

theorem dimPointLie_eq_of_closed_period_zero (hs : M.Smooth) (hc : V.ClosedTransported)
    (hp : V.data.p (whole X) = 0) (x : X) : V.dimPointLie x = V.data.g (whole X) := by
  have hx := V.covers x
  have hu := V.transported_univ_of_period_zero hs hp hx (hc x x hx)
  apply le_antisymm ((V.group_isGreatest (whole X)).2 ⟨x, Set.mem_univ _, rfl⟩)
  obtain ⟨y, _, hy⟩ := (V.group_isGreatest (whole X)).1
  rw [← hy]
  have h : y ∈ V.transported x (V.markedGroup x x) := hu.symm ▸ Set.mem_univ _
  exact V.transported_rank (V.markedGroup_rational hx) h

theorem group_eq_of_closed_period_zero (hs : M.Smooth) (hc : V.ClosedTransported)
    (hp : V.data.p (whole X) = 0) (Z : Subvariety X) : V.data.g Z = V.data.g (whole X) := by
  obtain ⟨x, _, hx⟩ := (V.group_isGreatest Z).1
  exact hx.symm.trans (V.dimPointLie_eq_of_closed_period_zero hs hc hp x)

end Variation

/-- Finiteness in arbitrary rank and source dimension. The input
can be any subset, without a closedness assumption. -/
theorem conclusion_closed_period_zero (V : Variation M r) (hs : M.Smooth)
    (hc : V.ClosedTransported) (hp : V.data.p (whole X) = 0) (A : Set X) :
    LocusConclusion V.data A :=
  locusConclusion_of_constant_group hs.1 (V.group_eq_of_closed_period_zero hs hc hp) A

end ZilberPink.Coordinates
