import ZilberPink.ReferenceLattice

/-!
# The variation on a monodromy-invariant lattice

Give every connected subpatch the reference coordinates using
one constant rational matrix. Integrality on overlaps follows
from the loop condition. Holomorphic filtration frames and
Griffiths transversality pass to the new markings.
-/

namespace ZilberPink.Coordinates.Variation.ReferenceLattice

open Filter

variable {r : ℕ}

private noncomputable def integerEntries (A : Mat r) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => ⌊(A i j).re⌋

private theorem map_integerEntries {e : RationalChange r} (h : e.integral) :
    (integerEntries e.l).map (Int.castRingHom ℂ) = e.l := by
  ext i j
  obtain ⟨n, hn⟩ := h.1 i j
  change (⌊(e.l i j).re⌋ : ℂ) = e.l i j
  simp [← hn]

private theorem cast_injective {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : A.map (Int.castRingHom ℂ) = B.map (Int.castRingHom ℂ)) : A = B :=
  Matrix.ext fun i j => Int.cast_injective (congrArg (fun T : Mat r => T i j) h)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {V : Variation M r} {z i j k x : X} (D : V.ReferenceLattice z)

/-- On overlaps the argument has integer entries. Values off
the overlaps play no part in the variation. -/
noncomputable def change (i j x : X) : Matrix (Fin r) (Fin r) ℤ :=
  integerEntries ((D.marking i).l * (V.change i j x).map (Int.castRingHom ℂ) * (D.marking j).v)

theorem cast_change (hi : x ∈ V.connectedPatch i) (hj : x ∈ V.connectedPatch j) :
    (D.change i j x).map (Int.castRingHom ℂ) =
      (D.marking i * V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj) *
        (D.marking j)⁻¹).l := by
  let g := D.marking i * V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj) *
    (D.marking j)⁻¹
  have hg : g.integral := by
    obtain ⟨t, ht, he⟩ := D.overlap hi hj
    unfold g
    rw [he]
    exact D.integral t ht
  change (integerEntries g.l).map (Int.castRingHom ℂ) = g.l
  exact map_integerEntries hg

theorem change_isometry (hi : x ∈ V.connectedPatch i) (hj : x ∈ V.connectedPatch j) (v u : Vec r) :
    let A := (D.change i j x).map (Int.castRingHom ℂ)
    pairing (D.e.pushPairing D.Q) (A.mulVec v) (A.mulVec u) = pairing (D.e.pushPairing D.Q) v u := by
  obtain ⟨t, ht, he⟩ := D.overlap hi hj
  dsimp only
  rw [D.cast_change hi hj, he, RationalChange.mul_l, RationalChange.mul_l, RationalChange.inv_l]
  simp only [← Matrix.mulVec_mulVec, D.e.pushPairing_isometry, D.isometry t ht]
  exact (D.e.pairing_pushPairing D.Q _ _).symm

/-- Re-mark the whole variation without changing the base. -/
noncomputable def variation (hs : M.Smooth) : Variation M r where
  weight := V.weight
  label := V.label
  patch := V.connectedPatch
  covers := V.mem_connectedPatch
  openPatch := V.open_connectedPatch hs
  change := D.change
  id_change i x hi := by
    apply cast_injective
    rw [D.cast_change hi hi, V.transition_self, mul_one, mul_inv_cancel]
    simp
  cocycle i j k x hi hj hk := by
    apply cast_injective
    rw [Matrix.map_mul, D.cast_change hi hj, D.cast_change hj hk, D.cast_change hi hk,
      ← RationalChange.mul_l]
    congr 1
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (V.transition _ _), V.transition_mul]
  locallyConstant i j x hi hj := by
    apply (V.locallyConstant i j x (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj)).mono
    intro y he
    simp only [change, he]
  Q _ := D.e.pushPairing D.Q
  H i x := (D.marking i).l * V.H i x
  polarized _ _ hi := D.polarized_marking hi
  isometry _ _ _ hi hj := D.change_isometry hi hj
  compatibility i j x hi hj p := by
    let t := V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj)
    have he : t.l.mulVec '' piece V.label (V.H j x) p = piece V.label (V.H i x) p :=
      V.compatibility i j x (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj) p
    rw [D.cast_change hi hj]
    change (D.marking i * t * (D.marking j)⁻¹).l.mulVec '' columnSpace ((D.marking j).l * V.H j x) _ =
      columnSpace ((D.marking i).l * V.H i x) _
    rw [columnSpace_mul, columnSpace_mul, ← RationalChange.comp_image]
    change ((D.marking i * t * (D.marking j)⁻¹) * D.marking j).l.mulVec '' piece V.label (V.H j x) p =
      (D.marking i).l.mulVec '' piece V.label (V.H i x) p
    rw [inv_mul_cancel_right]
    exact (RationalChange.comp_image _ _ _).trans (congrArg ((D.marking i).l.mulVec '' ·) he)
  transversality i d f hf ht := by
    obtain ⟨B, hB⟩ := V.transversality i d f hf (ht.mono fun _ h => V.connectedPatch_subset i h)
    exact ⟨_, hB.of_change (D.marking i).l (D.marking i).det_left_ne_zero
      (Eventually.of_forall fun t _ => (columnSpace_mul _ _ _).symm)⟩

theorem transition_eq (hs : M.Smooth) (hi : x ∈ (D.variation hs).patch i)
    (hj : x ∈ (D.variation hs).patch j) :
    (D.variation hs).transition hi hj = D.marking i *
      V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj) * (D.marking j)⁻¹ :=
  RationalChange.eq_of_left_eq (D.cast_change hi hj)

@[simp] theorem H_self (hs : M.Smooth) (x : X) : (D.variation hs).H z x = D.e.l * V.H z x := by
  change (D.marking z).l * V.H z x = _
  rw [D.marking_self]

end ZilberPink.Coordinates.Variation.ReferenceLattice
