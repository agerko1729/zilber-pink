import ZilberPink.BoundaryFlags
import ZilberPink.ClassCounts
import ZilberPink.CountEquations

/-!
# Bounded Hodge classes with polarized filtration germs at the boundary

Local equations for upper level sets of the class count descend
through integral isometries. If the filtration extends up to such
isometries with polarizable limit at the omitted points, the
boundary criterion makes these sets algebraic. Count stratification
then gives algebraic components for bounded local classes.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {b : Vec n}

theorem analytic_classCount (hw : V.weight = 0) (K l : ℕ) :
    M.PlotAnalyticSet {x | l ≤ V.classCount K x} := by
  intro d f hf
  let j := f 0
  have hj := V.covers j
  have hp := hf.eventually_of_near (V.openPatch j _ hj)
  obtain ⟨F, hF⟩ := V.transversality j d f hf hp
  have h₀ : F 0 ∈ polarizedFrames 0 V.label (V.Q j) :=
    ⟨hF.flags.self_of_nhds.1, V.H j j, hw ▸ V.polarized _ _ hj, hF.flags.self_of_nhds.2⟩
  obtain ⟨S, hS, he⟩ := exists_count_equations hF.analytic h₀ K l
  change ZerosAt {t | l ≤ V.classCount K (f t)} 0
  apply hS.congr
  filter_upwards [he, hp, hF.flags] with t ht hj' hflag
  have hpol : F t ∈ polarizedFrames 0 V.label (V.Q j) :=
    ⟨hflag.1, _, hw ▸ V.polarized _ _ hj', hflag.2⟩
  change t ∈ S ↔ l ≤ V.classCount K (f t)
  rw [ht hpol, V.classCount_eq K hj', boundedVectors_eq_of_step_eq (hflag.2 0)]
  rfl

theorem zerosAt_filled_classCount (hw : V.weight = 0) (P : M.ConePresentation) (K l : ℕ)
    (hn : b ≠ 0) (hb : V.ExtendsFlagsAt b) :
    ZerosAt (P.filled {x | l ≤ V.classCount K x}) b := by
  obtain ⟨Q, F, ha, hp, he⟩ := hb
  rw [hw] at hp
  obtain ⟨S, hS, ht⟩ := exists_count_equations ha hp K l
  have hc : ContinuousAt F b :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt
  have hd : ∀ᶠ z in 𝓝 b, (F z).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp hc).eventually_ne hp.1
  obtain ⟨_, H₀, h₀, _⟩ := hp
  apply P.zerosAt_filled_of_test hn hS
  filter_upwards [he, ht, hd] with z hz htest hd' x c hc' h
  obtain ⟨e, hie⟩ := hz x c hc' h
  have hB := V.polarized _ _ (V.covers x)
  rw [hw] at hB
  have hD := hB.of_rational_isometry h₀ e hie.2.1
  have hs (p : ℤ) : step V.label (F z) p = step V.label (e.l * V.H x x) p :=
    (hie.2.2 p).symm.trans (columnSpace_mul _ _ _).symm
  change l ≤ V.classCount K x ↔ z ∈ S
  rw [htest ⟨hd', _, hD, hs⟩, classCount, boundedVectors_ncard hie]

/-- Only the boundary approached by this particular upper level
set requires a filtration germ. -/
theorem isClosed_classCount_of_boundaryFlags (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (P : M.ConePresentation) (K l : ℕ)
    (he : ∀ b ∈ P.boundary ∩ closure (M.coneOf {x | l ≤ V.classCount K x}), V.ExtendsFlagsAt b) :
    IsClosed {x | l ≤ V.classCount K x} :=
  (ProjectiveModel.PlotAnalyticSet.isClosed_iff_boundary (V.analytic_classCount hw K l) hs P).mpr
    fun b hb => V.zerosAt_filled_classCount hw P K l hb.1.2 (he b hb)

theorem boundedComponents_of_boundaryFlags (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (P : M.ConePresentation) (he : ∀ b ∈ P.boundary ∩ closure M.repCone, V.ExtendsFlagsAt b) :
    V.HasBoundedComponents :=
  V.boundedComponents_of_closed_counts hw hs fun K l =>
    V.isClosed_classCount_of_boundaryFlags hw hs P K l
      (fun b hb => he b ⟨hb.1, closure_mono (M.coneOf_subset_repCone _) hb.2⟩)

end ZilberPink.Coordinates.Variation
