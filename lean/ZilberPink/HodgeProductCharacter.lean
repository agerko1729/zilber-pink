import ZilberPink.ENPolarization

/-!
# The Hodge torus of an arbitrary pure weight

The common weight factor cancels in comparing characters.
Torus reality, a pairing similitude and a positive Weil
form recover the individual polarization identities.
-/

namespace ZilberPink.Coordinates.HodgeProduct

noncomputable section
open Segre
variable {r s : ℕ}
variable {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

def chi (w p : ℤ) (z : ℂ) : ℂ := z^p * (star z)^(w-p)

theorem chi_mul (u v p q : ℤ) {z : ℂ} (hz : z ≠ 0) : chi u p z * chi v q z = chi (u+v) (p+q) z := by
  unfold chi
  rw [mul_mul_mul_comm,← zpow_add₀ hz,← zpow_add₀ (star_ne_zero.mpr hz),show u-p+(v-q)=u+v-(p+q) by omega]

theorem chi_injective {p q : ℤ} (h : ∀ z : ℂ, z ≠ 0 → chi w p z = chi w q z) : p = q := by
  apply torus_character_injective
  intro z hz
  have he (m : ℤ) : chi w m z = (z/star z)^m * (star z)^w := by
    rw [chi,zpow_sub₀ (star_ne_zero.mpr hz),div_zpow]
    ring
  have hh := h z hz
  simp only [he] at hh
  exact mul_right_cancel₀ (zpow_ne_zero _ (star_ne_zero.mpr hz)) hh

theorem piece_iff (w : ℤ) (hB : B.det ≠ 0) (p : ℤ) (v : Vec r) :
    v ∈ piece a B p ↔ ∀ z : ℂ, z ≠ 0 → (torusOperator w a B z).mulVec v = chi w p z • v := by
  have hu := isUnit_iff_ne_zero.mpr hB
  constructor
  · intro hv z _
    apply (column_action_iff a B _ (fun m => chi w m z)).mp _ p v hv
    simpa only [chi,mul_assoc] using (torusOperator_iff w a B hB z _).mp rfl
  · intro h
    refine ⟨B⁻¹.mulVec v,fun i hi => ?_,by rw [Matrix.mulVec_mulVec,B.mul_nonsing_inv hu,Matrix.one_mulVec]⟩
    by_contra hn
    apply hi
    apply chi_injective (w:=w)
    intro z hz
    have hh := congrArg B⁻¹.mulVec (h z hz)
    simp only [torusOperator,Matrix.mulVec_smul,Matrix.mulVec_mulVec,← mul_assoc,B.nonsing_inv_mul hu,one_mul] at hh
    rw [← Matrix.mulVec_mulVec] at hh
    apply mul_right_cancel₀ hn
    simpa only [chi,Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun hh i

open scoped ComplexOrder

theorem polarized_of_torus (hB : B.det ≠ 0) (hQ : Q.det ≠ 0)
    (hs : ∀ i j, Q i j = (-1:ℚ)^w * Q j i)
    (hr : ∀ z : ℂ, z ≠ 0 → (torusOperator w a B z).map (starRingEnd ℂ) = torusOperator w a B z)
    (hi : ∀ z : ℂ, z ≠ 0 → (torusOperator w a B z).transpose * Q.map (algebraMap ℚ ℂ) * torusOperator w a B z =
      (z^w * (star z)^w) • Q.map (algebraMap ℚ ℂ))
    (hp : ((Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a B Complex.I).PosDef) :
    Polarized w a Q B where
  basis := hB
  nondegenerate := hQ
  parity := hs
  realForm p v hv := by
    apply (piece_iff w hB _ _).mpr
    intro z hz
    have he := (piece_iff w hB _ _).mp hv z hz
    let T := torusOperator w a B z
    have hc : star (T.mulVec v) = T.mulVec (star v) := by
      funext i
      simpa only [T,hr z hz] using (starRingEnd ℂ).map_mulVec T v i
    change T.mulVec (star v) = _
    rw [← hc,he,star_smul,chi,star_mul,star_zpow₀,star_zpow₀,star_star,chi,sub_sub_cancel]
  orthogonal p q v u hv hu hn := by
    by_contra h
    apply hn
    apply chi_injective (w:=w+w)
    intro z hz
    let T := torusOperator w a B z
    let M := Q.map (algebraMap ℚ ℂ)
    have he : dotProduct (T.mulVec v) (M.mulVec (T.mulVec u)) =
        (z^w * (star z)^w) * dotProduct v (M.mulVec u) := by
      rw [dotProduct_comm (T.mulVec v),← Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hi z hz,
        Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    rw [(piece_iff w hB _ _).mp hv z hz,(piece_iff w hB _ _).mp hu z hz,Matrix.mulVec_smul,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,chi_mul _ _ _ _ hz] at he
    apply mul_right_cancel₀ h
    rw [pairing_eq_dotProduct,show chi (w+w) w z = z^w * (star z)^w by simp [chi]]
    exact he
  positive p v hv hn := by
    have he := (piece_iff w hB _ _).mp hv Complex.I Complex.I_ne_zero
    have ht : chi w p Complex.I = Complex.I^(2*p-w) := by
      rw [chi,show star Complex.I = Complex.I⁻¹ by simp,inv_zpow,← zpow_neg,← zpow_add₀ Complex.I_ne_zero]
      congr 1
      omega
    rw [ht] at he
    have h := hp.dotProduct_mulVec_pos hn
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,he,smul_dotProduct,
      smul_eq_mul,← pairing_eq_dotProduct] at h
    exact (Complex.pos_iff.mp h).1

end
end ZilberPink.Coordinates.HodgeProduct
