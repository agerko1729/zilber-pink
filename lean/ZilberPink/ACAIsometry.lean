import ZilberPink.TransportForm

/-! # Transport of a polarization under rational isometries -/

namespace ZilberPink.Coordinates

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q P : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem RationalChange.pushPairing_eq (e : RationalChange r)
    (h : ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    e.pushPairing Q = P := by
  have he (v u : Vec r) : pairing (e.pushPairing Q) v u = pairing P v u := by
    rw [e.pairing_pushPairing,← h,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e.lv,
      Matrix.one_mulVec,Matrix.one_mulVec]
  ext i j
  have ht := he (Pi.single i 1) (Pi.single j 1)
  simp only [pairing_eq_dotProduct,Matrix.mulVec_single_one,single_one_dotProduct,Matrix.col_apply,
    Matrix.map_apply] at ht
  exact (algebraMap ℚ ℂ).injective ht

theorem Polarized.transport_isometry (hB : Polarized w a Q B) (e : RationalChange r)
    (h : ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) : Polarized w a P (e.l * B) := by
  rw [← e.pushPairing_eq h]
  exact e.polarized_pushPairing hB

end ZilberPink.Coordinates
