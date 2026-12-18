import ZilberPink.ChosenPolarization
import ZilberPink.DetectorPairing

/-!
# Rational changes of the polarization matrix

Use the congruence by the inverse change of basis to carry
a polarization into the new rational coordinates.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B C : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem Polarized.of_piece_eq (hB : Polarized w a Q B) (hC : C.det ≠ 0)
    (he : ∀ p, piece a C p = piece a B p) : Polarized w a Q C := by
  refine ⟨hC, hB.nondegenerate, hB.parity, ?_, ?_, ?_⟩
  · simpa only [he] using hB.realForm
  · simpa only [he] using hB.orthogonal
  · simpa only [he] using hB.positive

namespace RationalChange

variable (e : RationalChange r)

noncomputable def rationalLeft : Matrix (Fin r) (Fin r) ℚ :=
  fun i j => (e.l_rat i j).choose

@[simp] theorem map_rationalLeft : e.rationalLeft.map (algebraMap ℚ ℂ) = e.l :=
  Matrix.ext fun i j => (e.l_rat i j).choose_spec

theorem det_rationalLeft_ne_zero : e.rationalLeft.det ≠ 0 := by
  intro h
  have he := (algebraMap ℚ ℂ).map_det e.rationalLeft
  change (algebraMap ℚ ℂ) e.rationalLeft.det = (e.rationalLeft.map (algebraMap ℚ ℂ)).det at he
  rw [h, map_zero, map_rationalLeft] at he
  exact e.det_left_ne_zero he.symm

/-- Matrix of the same pairing in coordinates obtained by applying `e`. -/
noncomputable def pushPairing (Q : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  e.reverse.rationalLeft.transpose * Q * e.reverse.rationalLeft

theorem pairing_pushPairing (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Vec r) :
    pairing (e.pushPairing Q) v u = pairing Q (e.v.mulVec v) (e.v.mulVec u) := by
  symm
  apply (pairing_isometry_iff Q (e.pushPairing Q) e.v).mpr _ v u
  rw [pushPairing, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, map_rationalLeft]
  rfl

theorem pushPairing_isometry (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Vec r) :
    pairing (e.pushPairing Q) (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u := by
  rw [e.pairing_pushPairing, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e.vl,
    Matrix.one_mulVec, Matrix.one_mulVec]

theorem polarized_pushPairing (hB : Polarized w a Q B) :
    Polarized w a (e.pushPairing Q) (e.l * B) := by
  have hstar (v : Vec r) : star (e.l.mulVec v) = e.l.mulVec (star v) := by
    have hr : e.l.map (starRingEnd ℂ) = e.l := by
      ext i j
      obtain ⟨q, hq⟩ := e.l_rat i j
      simp [← hq]
    have he : star (e.l.mulVec v) = (e.l.map (starRingEnd ℂ)).mulVec (star v) :=
      funext fun i => (starRingEnd ℂ).map_mulVec e.l v i
    rwa [hr] at he
  have hp (p) : piece a (e.l * B) p = e.l.mulVec '' piece a B p := columnSpace_mul _ _ _
  refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hB.basis, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pushPairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero e.reverse.det_rationalLeft_ne_zero hB.nondegenerate)
      e.reverse.det_rationalLeft_ne_zero
  · have he : Q.transpose = (-1 : ℚ) ^ w • Q := Matrix.ext fun i j => hB.parity j i
    have ht : (e.pushPairing Q).transpose = (-1 : ℚ) ^ w • e.pushPairing Q := by
      rw [pushPairing, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        he, smul_mul_assoc, mul_smul_comm, mul_assoc]
    exact fun i j => congrArg (fun A : Matrix (Fin r) (Fin r) ℚ => A j i) ht
  · simp only [hp]
    rintro p _ ⟨v, hv, rfl⟩
    exact ⟨star v, hB.realForm p v hv, (hstar v).symm⟩
  · simp only [hp]
    rintro p q _ _ ⟨v, hv, rfl⟩ ⟨u, hu, rfl⟩ h
    rw [e.pushPairing_isometry]
    exact hB.orthogonal p q v u hv hu h
  · simp only [hp]
    rintro p _ ⟨v, hv, rfl⟩ hn
    rw [hstar, e.pushPairing_isometry]
    exact hB.positive p v hv (fun h => hn (by rw [h, Matrix.mulVec_zero]))

end RationalChange
end ZilberPink.Coordinates
