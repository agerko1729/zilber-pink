import ZilberPink.ACBPieces

/-!
# Identifying nearby splittings

The sum of products of corresponding projections
intertwines the two splittings. For equal splittings
it is the identity, so it is invertible nearby.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set FixedPart SplitAnalytic
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r}
    {P T : ℤ → Mat r}

noncomputable def align (a : Fin r → ℤ) (P T : ℤ → Mat r) : Mat r :=
  ∑ p ∈ Finset.univ.image a, P p * T p

theorem continuous_align (a : Fin r → ℤ) :
    Continuous (fun x : (ℤ → Mat r) × (ℤ → Mat r) => align a x.1 x.2) := by
  unfold align
  fun_prop

theorem Splits.mul (h : Splits w a Q P) (p q : ℤ) :
    P p * P q = if p = q then P q else 0 := by
  ext i j
  have hh := congrFun (h.comp p q (Pi.single j 1)) i
  rw [mulVec_mulVec] at hh
  split <;> simp_all

theorem Splits.align_self (h : Splits w a Q P) : align a P P = 1 := by
  unfold align
  simp only [h.mul,ite_true]
  ext i j
  have hh := h.sum_eq (Pi.single j 1)
  rw [← Matrix.sum_mulVec] at hh
  simpa [Matrix.one_apply,Pi.single_apply] using congrFun hh i

theorem Splits.intertwine (hP : Splits w a Q P) (hT : Splits w a Q T) (q : ℤ) :
    P q * align a P T = align a P T * T q := by
  unfold align
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [← mul_assoc,mul_assoc (P p),hP.mul,hT.mul]
  by_cases he : p = q
  · subst p; simp
  simp [he,Ne.symm he]

theorem parts_conjugate (a : Fin r → ℤ) (B C : Mat r) (p : ℤ) :
    parts a (B*C) p = B * parts a C p * B⁻¹ := by
  simp only [parts,projector,op,Matrix.mul_inv_rev,mul_sub,sub_mul,mul_assoc]

theorem Splits.parts_align (hP : Splits w a Q P) (hB : Polarized w a Q B)
    (ha : (align a P (parts a B)).det ≠ 0) :
    parts a (align a P (parts a B) * B) = P := by
  funext p
  rw [parts_conjugate, ← hP.intertwine (splits_parts hB),mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),mul_one]

theorem piece_iff_parts (hB : B.det ≠ 0) (p : ℤ) (v : Vec r) :
    v ∈ piece a B p ↔ (parts a B p).mulVec v = v := by
  refine ⟨fun h => (parts_piece hB h p).trans (if_pos rfl),fun h => ?_⟩
  rw [← h,parts_apply]
  exact hodgeComponent_mem ..

theorem pieces_eq_of_parts (hB : B.det ≠ 0) (hC : C.det ≠ 0) (he : parts a B = parts a C) (p : ℤ) :
    piece a B p = piece a C p := by
  ext v
  rw [piece_iff_parts hB,piece_iff_parts hC,he]

theorem steps_eq_of_parts (hB : B.det ≠ 0) (hC : C.det ≠ 0) (he : parts a B = parts a C) (p : ℤ) :
    step a B p = step a C p := by
  let e := RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ))
  have hh : ∀ q, e.l.mulVec '' piece a B q = piece a C q := by
    intro q
    simpa [e,RationalChange.ofLattice,LinearMap.toMatrix'_id] using pieces_eq_of_parts hB hC he q
  simpa [e,RationalChange.ofLattice,LinearMap.toMatrix'_id] using e.step_image hB hC hh p

theorem Splits.polarized (h : Splits w a Q (parts a C)) (hC : C.det ≠ 0) (hB : Polarized w a Q B) :
    Polarized w a Q C := by
  refine ⟨hC,hB.nondegenerate,hB.parity,?_,?_,?_⟩
  · intro p v hv
    rw [piece_iff_parts hC,← h.conj,(piece_iff_parts hC _ _).mp hv]
  · intro p q v u hv hu hn
    rw [← (piece_iff_parts hC _ _).mp hv,← (piece_iff_parts hC _ _).mp hu]
    exact h.orthogonal p q hn v u
  intro p v hv hn
  have he := (piece_iff_parts hC p v).mp hv
  by_contra! hh
  exact hn (he.symm.trans (h.eq_zero (by rw [componentMass,he]; exact hh)))

end ZilberPink.Coordinates.PuncturedLine
