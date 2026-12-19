import ZilberPink.ABSTwists
import ZilberPink.ABPBoundary
import ZilberPink.DetectorFormats

/-!
# Boundary tests in the prescribed detector formats

A polarizable boundary frame supplies uniform bounds and trivial
twists. More generally, branches for one detector per point and
marking suffice for all transported point-group loci.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m k d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {i : X} {v : Word r m k → ℂ} {b : Vec n}

theorem ExtendsFlagsAt.invariantTensorFrame (h : V.ExtendsFlagsAt b) (hv : IntegralVec v) :
    V.InvariantTensorFrameAt i v b := by
  obtain ⟨Q,F,ha,hF,he⟩ := h
  have hc : ContinuousAt F b :=
    continuousAt_pi.mpr fun s => continuousAt_pi.mpr fun t => (ha s t).continuousAt
  obtain ⟨U,hU⟩ := finite_balanced_near_frame hF m k (pair m k (V.Q i) v v).re
  obtain ⟨C,hC⟩ := (U.finite_toSet.image norm).bddAbove
  obtain ⟨hd,H,hH,_⟩ := hF
  refine ⟨Q,F,univ,C,ha,?_⟩
  filter_upwards [he,hc.eventually hU,(continuous_id.matrix_det.continuousAt.comp hc).eventually_ne hd]
    with z hz hU hd x a ha he
  obtain ⟨e,hi,hQ,ht⟩ := hz x a ha he
  refine ⟨hd,1,by simp,e,by rw [one_mul]; exact ⟨hi,hQ,ht⟩,fun _ _ => by simp,?_⟩
  intro u hu hb
  have hB := (V.polarized _ _ (V.covers x)).of_rational_isometry hH e hQ
  have hf (p) : step V.label (F z) p = step V.label (e.l * V.H x x) p :=
    (ht p).symm.trans (columnSpace_mul ..).symm
  have hm := hU _ hB hf u (integral_of_copy hv hu) hb (congrArg Complex.re (pair_of_copy hu)).le
  exact ⟨mem_univ _,hC ⟨u,hm,rfl⟩⟩

variable (V) (P : M.ConePresentation)

/-- Each point group has a detector from the prescribed finite formats
whose orbit has branches at the boundary points it approaches. -/
def DetectorBranches : Prop :=
  ∀ i x, x ∈ V.patch i → ∃ D : LineDetector (V.markedGroup i x), (D.m,D.k) ∈ V.detectorFormats ∧
    ∀ b ∈ P.boundary ∩ closure (M.coneOf (V.orbitLocus i D.v)), V.TensorBranchesAt i D.v b

theorem detectorBranches_of_invariantTensorFrames
    (h : ∀ (i x : X), x ∈ V.patch i → ∀ (m k : ℕ), (m,k) ∈ V.detectorFormats →
      ∀ (v : Word r m k → ℂ), IntegralVec v → v ≠ 0 → Balanced V.weight V.label (V.H i x) v →
      ∀ b ∈ P.boundary ∩ closure (M.coneOf (V.orbitLocus i v)), V.InvariantTensorFrameAt i v b) :
    V.DetectorBranches P := by
  intro i x hx
  obtain ⟨D,hD⟩ := exists_detector_in_formats V.weight V.label le_rfl (V.polarized i x hx).basis
  exact ⟨D,hD,fun b hb => (h i x hx D.m D.k hD D.v D.integral D.ne (V.balanced_detector hx D) b hb).branches D.integral⟩

variable {V P}

theorem DetectorBranches.closedTransported (h : V.DetectorBranches P) (hs : M.SmoothOfDim d) :
    V.ClosedTransported := by
  intro i x hx
  obtain ⟨D,_,hD⟩ := h i x hx
  rw [V.transported_eq_orbitLocus hx D]
  exact V.isClosed_orbitLocus_of_tensorBranches P hs D.integral hD

theorem DetectorBranches.domainGeometry [IrreducibleSpace X] (h : V.DetectorBranches P)
    (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (ha : V.AnalyticPeriodClosure hΓ)
    (hb : P.BoundaryEquations (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)) :
    V.DomainGeometry hΓ :=
  (V.domainGeometry_iff_boundary hs hΓ hl ha P).mpr
    ⟨(V.closedTransported_iff_boundary hs.2 P).mp (h.closedTransported hs.2),hb⟩

end ZilberPink.Coordinates.Variation
