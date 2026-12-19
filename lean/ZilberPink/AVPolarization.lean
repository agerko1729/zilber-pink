import ZilberPink.AVEmbedding
import ZilberPink.HCAdjoint

/-!
# Restriction of a weight-zero polarization

For the restricted pairing the adjoint is a left inverse of the
inclusion. It respects every torus for which the inclusion is a
Hodge map, with the same matrix in the flat marking.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

variable {r s : ℕ} (E : IntegralEmbedding r s) {a : Fin r → ℤ} {b : Fin s → ℤ}
    {B : Mat r} {C : Mat s} {Q : Matrix (Fin r) (Fin r) ℚ}

def form (Q : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin s) (Fin s) ℚ :=
  let T := E.entry.map (Int.castRingHom ℚ)
  T.transpose * Q * T

theorem form_map (Q : Matrix (Fin r) (Fin r) ℚ) :
    (E.form Q).map (algebraMap ℚ ℂ) = E.A.transpose * Q.map (algebraMap ℚ ℂ) * E.A := by
  have h : (E.entry.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = E.A := by ext; simp [A]
  simp only [form, Matrix.map_mul, Matrix.transpose_map, h]

theorem pairing_form (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Vec s) :
    pairing (E.form Q) v u = pairing Q (E.A.mulVec v) (E.A.mulVec u) := by
  rw [pairing_eq_dotProduct, pairing_eq_dotProduct, form_map, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem polarized (hB : Polarized 0 a Q B) (hC : C.det ≠ 0) (he : E.Compatible a B b C) :
    Polarized 0 b (E.form Q) C := by
  have hc : (E.form Q).det ≠ 0 := by
    have h := (MTQuotient.restricted_form_unit hB E.rational_A E.injective (he _ Complex.I_ne_zero)).ne_zero
    rw [← E.form_map] at h
    change ((algebraMap ℚ ℂ).mapMatrix (E.form Q)).det ≠ 0 at h
    rwa [← RingHom.map_det, map_ne_zero] at h
  have hp := WeightZeroMap.piece_iff he hC hB.basis E.injective
  refine ⟨hC, hc, ?_, ?_, ?_, ?_⟩
  · have hq : Q.transpose = Q := by ext i j; simpa using hB.parity j i
    have ht : (E.form Q).transpose = E.form Q := by
      simp only [form, Matrix.transpose_mul, Matrix.transpose_transpose, hq, Matrix.mul_assoc]
    intro i j
    simpa using (congrFun (congrFun ht i) j).symm
  · intro p v hv
    apply (hp _ _).mp
    rw [← E.star_A]
    exact hB.realForm _ _ ((hp _ _).mpr hv)
  · intro p q v u hv hu hn
    rw [pairing_form]
    exact hB.orthogonal p q _ _ ((hp _ _).mpr hv) ((hp _ _).mpr hu) hn
  · intro p v hv hn
    rw [pairing_form, ← E.star_A]
    apply hB.positive p _ ((hp _ _).mpr hv)
    exact fun h => hn (E.injective (h.trans (Matrix.mulVec_zero _).symm))

theorem exists_projection (hB : Polarized 0 a Q B) (hC : C.det ≠ 0) (he : E.Compatible a B b C) :
    ∃ P : MTQuotient r s, P.sectionMap = E.A ∧
      (E.form Q).map (algebraMap ℚ ℂ) * P.q = E.A.transpose * Q.map (algebraMap ℚ ℂ) := by
  have h := E.polarized hB hC he
  obtain ⟨P, hp, hs⟩ := MTQuotient.exists_adjoint hB h E.rational_A E.injective (he _ Complex.I_ne_zero)
  refine ⟨P, ?_, hp⟩
  rw [hs, ← E.form_map, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h.form_unit, Matrix.mul_one]

theorem exists_quotient (hB : Polarized 0 a Q B) (hC : C.det ≠ 0) (he : E.Compatible a B b C) :
    ∃ P : MTQuotient r s, P.sectionMap = E.A ∧ P.Compatible 0 a B b C := by
  obtain ⟨P, hs, hp⟩ := E.exists_projection hB hC he
  exact ⟨P, hs, MTQuotient.compatible_of_adjoint hB (E.polarized hB hC he) he hp⟩

end ZilberPink.Coordinates.IntegralEmbedding
