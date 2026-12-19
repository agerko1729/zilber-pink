import ZilberPink.TRProjection
import ZilberPink.TRRelativeHom
import ZilberPink.MTPullbackRanks

/-!
# Intrinsic representations and rank comparison over regular maps

On smooth bases the local group can always be taken to be
a single rational group throughout a neighborhood. Its
homomorphism need only be regular on that group. The
rank comparisons apply to the Zariski closures of the
images of irreducible subvarieties under regular maps.
-/

namespace ZilberPink.Coordinates.Variation.LocalHodgeRepresentation

open Set

theorem iff_groups {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} (hs : M.Smooth) : V.LocalHodgeRepresentation W ↔
    ∀ x, ∃ (i j : X) (G : Set (Mat r)) (φ : Mat r → Mat s), RationalGroup G ∧ GroupRegularHom G φ ∧
      M.Near x (fun y => y ∈ V.patch i ∧ y ∈ W.patch j ∧ hodgeTorus V.weight V.label (V.H i y) ⊆ G ∧
        ∀ z : ℂ, z ≠ 0 → φ (torusOperator V.weight V.label (V.H i y) z) =
          torusOperator W.weight W.label (W.H j y) z) := by
  refine ⟨fun h x => ?_, of_groups⟩
  obtain ⟨i, j, φ, hp⟩ := h x
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨y, _, hy, hi, hg, _⟩ := V.local_control (Y := whole X) A hp.self.1 hp
  have hG := V.markedGroup_rational hi
  refine ⟨i, j, _, φ, hG, hy.2.2.1.groupRegularHom hG, (hp.and hg).mono ?_⟩
  rintro u ⟨hu, ht⟩
  exact ⟨hu.1, hu.2.1, (torus_le_pointGroup _ _ _).trans (ht (mem_univ u)).2, hu.2.2.2⟩

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X]
    [TopologicalSpace T] [IrreducibleSpace T] {n m r s : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {V : Variation M r} {W : Variation N s} {f : X → T} {hf : M.RegularInCharts N f}
    (h : V.LocalHodgeRepresentation (W.pullback hf)) (hs : M.Smooth) (ht : N.Smooth)
    {Z Y : Subvariety X}

include h ht in
theorem orbit_le_imageClosure (Y : Subvariety X) :
    W.data.a (hf.imageClosure Y) ≤ V.data.a Y := by
  rw [← (W.pullback_ranks hf ht Y).2]
  exact h.orbit_le Y

include h hs ht in
theorem max_of_max_imageClosure {x : X} (hx : x ∈ (Y : Set X))
    (hm : V.pointOrbitRank x = V.data.a Y) :
    W.pointOrbitRank (f x) = W.data.a (hf.imageClosure Y) :=
  (h.max_of_max hs hx hm).trans (W.pullback_ranks hf ht Y).2

include h hs ht in
theorem projectionRanks_imageClosure (hle : Z ≤ Y) :
    Filtered.ProjectionRanks (V.data.a Z) (V.data.a Y)
      (W.data.a (hf.imageClosure Z)) (W.data.a (hf.imageClosure Y)) := by
  rw [← (W.pullback_ranks hf ht Z).2, ← (W.pullback_ranks hf ht Y).2]
  exact h.projectionRanks hs hle

include h hs ht in
theorem increment_imageClosure (hle : Z ≤ Y) :
    V.data.a Z - W.data.a (hf.imageClosure Z) ≤ V.data.a Y - W.data.a (hf.imageClosure Y) :=
  (h.projectionRanks_imageClosure hs ht hle).increment

variable {B : Type} [TopologicalSpace B] [IrreducibleSpace B] {d : ℕ}
    {P : ProjectiveModel B d} {U : Variation P r} {g : X → B} {hg : M.RegularInCharts P g}

/-- A comparison on a common source gives all four ranks on the two
image closures, even when neither map factors through the other. -/
theorem projectionRanks_imageClosures (hq : (U.pullback hg).LocalHodgeRepresentation (W.pullback hf))
    (hs : M.Smooth) (hb : P.Smooth) (ht : N.Smooth) (hle : Z ≤ Y) :
    Filtered.ProjectionRanks (U.data.a (hg.imageClosure Z)) (U.data.a (hg.imageClosure Y))
      (W.data.a (hf.imageClosure Z)) (W.data.a (hf.imageClosure Y)) := by
  rw [← (U.pullback_ranks hg hb Z).2, ← (U.pullback_ranks hg hb Y).2]
  exact hq.projectionRanks_imageClosure hs ht hle

end ZilberPink.Coordinates.Variation.LocalHodgeRepresentation
