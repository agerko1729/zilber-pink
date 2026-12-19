import ZilberPink.RemarkingData
import ZilberPink.HodgeDomain

/-!
# A common reference marking

Shrinking markings to connected patches and transporting to a
single reference fiber makes all transitions elements of its
monodromy group. All marked flags are then in one real orbit.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X) {i j x : X}

noncomputable def originalLattice : V.ReferenceLattice z :=
  V.referenceLattice z 1 (by
    rintro _ ⟨γ,rfl⟩
    simpa using V.transportChange_integral γ)

noncomputable def based : Variation M r := (V.originalLattice z).variation hs

@[simp] theorem based_data : (V.based hs z).data = V.data := (V.originalLattice z).data_eq hs

theorem based_transition (hi : x ∈ (V.based hs z).patch i) (hj : x ∈ (V.based hs z).patch j) :
    (V.based hs z).transition hi hj ∈ V.monodromyGroup z := by
  let D := V.originalLattice z
  obtain ⟨t, ht, he⟩ := D.overlap hi hj
  change (D.variation hs).transition hi hj ∈ _
  rw [D.transition_eq hs, he, show D.e = 1 from rfl, one_mul, inv_one, mul_one]
  exact ht

theorem based_H (i x : X) :
    (V.based hs z).H i x = (V.referenceTransport z i).l * V.H i x := by
  change (1 * V.referenceTransport z i).l * _ = _
  rw [one_mul]

theorem based_in_orbit (hi : x ∈ (V.based hs z).patch i) :
    (V.based hs z).H i x ∈ orbitFrames V.label (realIdentityGroup (V.genericGroup z)) (V.H z z) := by
  obtain ⟨γ, hγ⟩ := V.exists_transition_path hi (V.mem_connectedPatch x)
  obtain ⟨η, hη⟩ := V.exists_referenceTransport z i
  have h := V.transportedFrame_mem_hodgeDomain hs (γ.trans η)
  have he (p) : step V.label ((V.based hs z).H i x) p = step V.label (V.transportedFrame (γ.trans η)).val p := by
    rw [V.based_H]
    change step V.label _ p = step V.label ((V.transportChange (γ.trans η)).l * V.H x x) p
    rw [V.transportChange_trans_mul, hγ, hη, RationalChange.mul_l, mul_assoc]
    let e := V.referenceTransport z i
    let c := V.transition (V.connectedPatch_subset i hi) (V.covers x)
    have hh : step V.label (c.l * V.H x x) p = step V.label (V.H i x) p :=
      (columnSpace_mul _ _ _).trans (V.transition_step _ _ _)
    exact (columnSpace_mul _ _ _).trans
      ((congrArg (e.l.mulVec '' ·) hh.symm).trans (columnSpace_mul _ _ _).symm)
  exact mem_orbitFrames_of_step_eq ((V.based hs z).polarized i x hi).basis he h

theorem based_markedGroup (x : X) : (V.based hs z).markedGroup x x ⊆ V.genericGroup z := by
  obtain ⟨γ, he⟩ := V.exists_referenceTransport z x
  have h : (V.transportChange γ).act '' V.markedGroup x x = (V.based hs z).markedGroup x x := by
    change _ = pointGroup V.weight V.label ((V.based hs z).H x x)
    rw [V.based_H, ← he]
    exact (V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  exact fun _ ht => ⟨x, γ, h.symm ▸ ht⟩

end ZilberPink.Coordinates.Variation
