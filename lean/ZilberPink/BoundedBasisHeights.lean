import ZilberPink.PointBasisHeight
import ZilberPink.SmoothSpecial
import ZilberPink.ChosenPolarization

/-!
# A basis-height criterion in one reference lattice

At a generic point of each special subvariety, allow any
integral isometry to a fixed reference lattice. A bound on
the Hodge basis heights in that lattice gives finitely many
groups there. Their transported loci have finitely many
maximal components under the closedness hypothesis.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

private theorem transported_subset_of_isometry {i j : X} {G H : Set (Mat r)}
    {e : RationalChange r} (he : e.integral)
    (hi : ∀ v u, pairing (V.Q j) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q i) v u)
    (hg : MapsTo e.act G H) : V.transported i G ⊆ V.transported j H := by
  rintro x ⟨l, hl, d, hd, hq, ht⟩
  refine ⟨l, hl, e.comp d, RationalChange.integral_comp he hd, ?_, ?_⟩
  · intro v u
    change pairing (V.Q j) ((e.l * d.l).mulVec v) ((e.l * d.l).mulVec u) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hi, hq]
  · intro T hT
    rw [e.comp_act]
    exact hg (ht hT)

theorem transported_eq_of_isometry {i j : X} {G H : Set (Mat r)}
    {e : RationalChange r} (he : e.integral)
    (hi : ∀ v u, pairing (V.Q j) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q i) v u)
    (hg : e.act '' G = H) : V.transported i G = V.transported j H := by
  refine Subset.antisymm (V.transported_subset_of_isometry he hi (fun _ h => hg ▸ mem_image_of_mem _ h))
    (V.transported_subset_of_isometry (e := e.reverse) ⟨he.2, he.1⟩ ?_ ?_)
  · intro v u
    change pairing (V.Q i) (e.v.mulVec v) (e.v.mulVec u) = pairing (V.Q j) v u
    rw [← hi, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e.lv, Matrix.one_mulVec, Matrix.one_mulVec]
  · rw [← hg]
    rintro _ ⟨T, ht, rfl⟩
    rwa [e.reverse_act]

variable [IrreducibleSpace X]

/-- The height is computed after an integral isometry from a local
marking at a generic point to the reference polarized lattice. -/
def basesBelow (z : X) (H : ℕ) : Set (Subvariety X) :=
  {Z | ∃ x ∈ (Z : Set X), V.dimPointLie x = V.data.g Z ∧ ∃ i, x ∈ V.patch i ∧
    ∃ e : RationalChange r, e.integral ∧
      (∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q i) v u) ∧
      pointBasisHeight V.weight V.label (e.l * V.H i x) ≤ H}

def BoundedBasisHeights (z : X) (U : Set (Subvariety X)) : Prop :=
  ∃ H, U ⊆ V.basesBelow z H

theorem basesBelow_mono (z : X) : Monotone (V.basesBelow z) :=
  fun _ _ h _ ⟨x, hx, hg, i, hi, e, he, hq, hd⟩ => ⟨x, hx, hg, i, hi, e, he, hq, hd.trans h⟩

theorem exists_basesBelow (z : X) (Z : Subvariety X) : ∃ H, Z ∈ V.basesBelow z H := by
  letI := M.pathConnected_points
  obtain ⟨x, hx, hg⟩ := (V.group_isGreatest Z).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  exact ⟨_, x, hx, hg, x, V.covers x, V.transportChange γ, V.transportChange_integral γ,
    V.transportChange_isometry γ, le_rfl⟩

theorem boundedBasisHeights_of_finite (z : X) {U : Set (Subvariety X)} (h : U.Finite) :
    V.BoundedBasisHeights z U := by
  choose b hb using V.exists_basesBelow z
  obtain ⟨H, hH⟩ := (h.image b).bddAbove
  exact ⟨H, fun Z hZ => V.basesBelow_mono z (hH (mem_image_of_mem b hZ)) (hb Z)⟩

theorem finite_special_basesBelow (hs : M.Smooth) (ht : V.ClosedTransported) (z : X) (H : ℕ) :
    (V.data.special ∩ V.basesBelow z H).Finite := by
  letI := M.noetherian
  let U := {G | ∃ B, Polarized V.weight V.label (V.Q z) B ∧
    pointBasisHeight V.weight V.label B ≤ H ∧ pointGroup V.weight V.label B = G}
  have hU : U.Finite := finite_pointGroups_of_basisHeight _ _ _ _
  let W := {S ∈ V.transported z '' U | IsClosed S}
  have hW : W.Finite := (hU.image _).subset fun _ h => h.1
  have hf : (⋃ S ∈ W, maximalMembers (inside S)).Finite :=
    hW.biUnion fun S hS => finite_maximalMembers_inside hS.2
  apply hf.subset
  rintro Z ⟨hZ, x, hx, hg, i, hi, e, he, hq, hb⟩
  let G := pointGroup V.weight V.label (e.l * V.H i x)
  have hG : G ∈ U :=
    ⟨_, (V.polarized i x hi).of_rational_isometry (V.polarized _ _ (V.covers z)) e hq, hb, rfl⟩
  have hiG : e.act '' V.markedGroup i x = G := e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  have hS : V.transported i (V.markedGroup i x) ∈ W :=
    ⟨⟨G, hG, (V.transported_eq_of_isometry he hq hiG).symm⟩, ht i x hi⟩
  exact mem_iUnion₂.mpr ⟨_, hS, (V.special_iff_maximal_transported_smooth hs hx hi hg).mp hZ⟩

/-- For any family of special subvarieties the reference lattice
may be fixed in advance. Only closedness of transported loci is
needed beyond smoothness. -/
theorem finite_iff_boundedBasisHeights (hs : M.Smooth) (ht : V.ClosedTransported)
    (z : X) {U : Set (Subvariety X)} (hu : U ⊆ V.data.special) :
    U.Finite ↔ V.BoundedBasisHeights z U := by
  refine ⟨V.boundedBasisHeights_of_finite z, ?_⟩
  rintro ⟨H, hH⟩
  exact (V.finite_special_basesBelow hs ht z H).subset (subset_inter hu hH)

end ZilberPink.Coordinates.Variation
