import ZilberPink.HodgeMetric
import ZilberPink.Interpolation

/-!
# The pure summands of a weight-zero representation

The torus characters recover the summands. Reality of the operators,
invariance of the form and positivity of the Weil form therefore imply
the polarization identities for the individual summands.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem torus_character_injective {p q : ℤ}
    (h : ∀ z : ℂ, z ≠ 0 → (z / star z) ^ p = (z / star z) ^ q) : p = q := by
  have aux (u v : ℤ) (hl : u < v) (he : ∀ z : ℂ, z ≠ 0 → (z / star z) ^ u = (z / star z) ^ v) :
      False := by
    obtain ⟨n, z, c, hz, hc⟩ := torus_interpolation (u - v).natAbs
    have hv (k : Fin n) : (z k / star (z k)) ^ (u - v) = 1 := by
      have hn := div_ne_zero (hz k) (star_ne_zero.mpr (hz k))
      rw [zpow_sub₀ hn, he _ (hz k), div_self (zpow_ne_zero _ hn)]
    have hp := hc (u - v) (by omega) (by omega)
    have hq := hc 0 (by omega) (by omega)
    simp only [hv, if_pos (sub_neg.mpr hl)] at hp
    simp only [zpow_zero, if_neg (lt_irrefl _)] at hq
    exact one_ne_zero (hp.symm.trans hq)
  rcases lt_trichotomy p q with h' | h' | h'
  · exact (aux p q h' h).elim
  · exact h'
  · exact (aux q p h' (fun z hz => (h z hz).symm)).elim

theorem weightZero_piece_iff (hB : B.det ≠ 0) (p : ℤ) (v : Vec r) :
    v ∈ piece a B p ↔ ∀ z : ℂ, z ≠ 0 →
      (torusOperator 0 a B z).mulVec v = (z / star z) ^ p • v := by
  have hu := isUnit_iff_ne_zero.mpr hB
  have he (z : ℂ) (m : ℤ) : z ^ m * (star z) ^ (0 - m) = (z / star z) ^ m := by
    rw [zero_sub, zpow_neg, div_zpow, div_eq_mul_inv]
  constructor
  · intro hv z _
    apply (column_action_iff a B _ (fun m => (z / star z) ^ m)).mp _ p v hv
    simpa only [mul_assoc, he] using (torusOperator_iff 0 a B hB z _).mp rfl
  · intro h
    refine ⟨B⁻¹.mulVec v, fun i hi => ?_, by rw [Matrix.mulVec_mulVec, B.mul_nonsing_inv hu, Matrix.one_mulVec]⟩
    by_contra hn
    apply hi
    apply torus_character_injective
    intro z hz
    have hh := congrArg B⁻¹.mulVec (h z hz)
    simp only [torusOperator, he, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← mul_assoc,
      B.nonsing_inv_mul hu, one_mul] at hh
    rw [← Matrix.mulVec_mulVec] at hh
    apply mul_right_cancel₀ hn
    simpa only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun hh i

open scoped ComplexOrder

theorem polarized_zero_of_torus (hB : B.det ≠ 0) (hQ : Q.det ≠ 0) (hs : Q.transpose = Q)
    (hr : ∀ z : ℂ, z ≠ 0 → (torusOperator 0 a B z).map (starRingEnd ℂ) = torusOperator 0 a B z)
    (hi : ∀ z : ℂ, z ≠ 0 → ∀ v u, pairing Q ((torusOperator 0 a B z).mulVec v)
      ((torusOperator 0 a B z).mulVec u) = pairing Q v u)
    (hp : ((Q.map (algebraMap ℚ ℂ)).transpose * torusOperator 0 a B Complex.I).PosDef) :
    Polarized 0 a Q B where
  basis := hB
  nondegenerate := hQ
  parity i j := by simpa using (congrFun (congrFun hs i) j).symm
  realForm p v hv := by
    apply (weightZero_piece_iff hB _ _).mpr
    intro z hz
    have he := (weightZero_piece_iff hB _ _).mp hv z hz
    let T := torusOperator 0 a B z
    have hc : star (T.mulVec v) = T.mulVec (star v) := by
      funext i
      simpa only [T, hr z hz] using (starRingEnd ℂ).map_mulVec T v i
    change T.mulVec (star v) = _
    change T.mulVec v = _ at he
    rw [← hc, he, star_smul, star_zpow₀, star_div₀, star_star, zero_sub, zpow_neg, ← inv_zpow, inv_div]
  orthogonal p q v u hv hu hn := by
    by_contra h
    apply hn
    apply torus_character_injective
    intro z hz
    have he := hi z hz v u
    rw [(weightZero_piece_iff hB _ _).mp hv z hz, (weightZero_piece_iff hB _ _).mp hu z hz] at he
    simp only [pairing_eq_dotProduct, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at he
    apply mul_right_cancel₀ h
    rw [zpow_add₀ (div_ne_zero hz (star_ne_zero.mpr hz)), zpow_zero, one_mul,
      pairing_eq_dotProduct, mul_assoc]
    exact (mul_left_comm _ _ _).trans he
  positive p v hv hn := by
    have he := (weightZero_piece_iff hB _ _).mp hv Complex.I Complex.I_ne_zero
    have ht : (Complex.I / star Complex.I) ^ p = Complex.I ^ (2 * p - 0) := by
      rw [show star Complex.I = Complex.I⁻¹ by simp, div_eq_mul_inv, inv_inv, sub_zero, zpow_mul]
      simp only [zpow_two]
    rw [ht] at he
    have h := hp.dotProduct_mulVec_pos hn
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, he, smul_dotProduct,
      smul_eq_mul, ← pairing_eq_dotProduct] at h
    exact (Complex.pos_iff.mp h).1

end ZilberPink.Coordinates
