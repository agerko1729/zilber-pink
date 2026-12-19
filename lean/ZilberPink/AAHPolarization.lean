import ZilberPink.LatticeRemarking
import Mathlib.RingTheory.Localization.Integer

/-!
# Clearing the polarization in reference markings

The rational form is constant in these markings, so the
same positive integer clears its denominators on every
patch. We make no unimodularity assertion.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

theorem pairing_int_multiple (k : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Vec r) :
    pairing ((k : ℚ) • Q) v u = (k : ℂ) * pairing Q v u := by
  simp only [pairing,Matrix.smul_apply,smul_eq_mul,Rat.cast_mul,Rat.cast_intCast,Finset.mul_sum,mul_assoc]

theorem Polarized.int_multiple {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {A : Mat r} (h : Polarized w a Q A) {k : ℤ} (hk : 0 < k) : Polarized w a ((k : ℚ) • Q) A := by
  refine ⟨h.basis,?_,?_,h.realForm,?_,?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hk.ne')) h.nondegenerate
  · intro i j
    simp only [Matrix.smul_apply,smul_eq_mul]
    rw [h.parity i j,mul_left_comm]
  · intro p q v u hv hu hn
    rw [pairing_int_multiple,h.orthogonal p q v u hv hu hn,mul_zero]
  · intro p v hv hn
    rw [pairing_int_multiple,mul_left_comm,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]
    exact mul_pos (by exact_mod_cast hk) (h.positive p v hv hn)

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

def scalePolarization (V : Variation M r) {k : ℤ} (hk : 0 < k) : Variation M r where
  __ := V
  Q i := (k : ℚ) • V.Q i
  polarized i x hx := (V.polarized i x hx).int_multiple hk
  isometry i j x hi hj v u := by
    dsimp only
    rw [pairing_int_multiple,pairing_int_multiple,V.isometry i j x hi hj v u]

variable [IrreducibleSpace X] {V : Variation M r} {z : X} (L : V.ReferenceLattice z) (hs : M.Smooth)

theorem ReferenceLattice.exists_integral_polarization :
    ∃ (k : ℤ) (hk : 0 < k) (Q : Matrix (Fin r) (Fin r) ℤ), ∀ i,
      ((L.variation hs).scalePolarization hk).Q i = Q.map (Int.castRingHom ℚ) := by
  let S := L.e.pushPairing L.Q
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun a : Fin r × Fin r => S a.1 a.2)
  have hn : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have he (i j) : ∃ k : ℤ, (k : ℚ) = (d : ℤ) * S i j := by
    obtain ⟨k,hk⟩ := hd (i,j)
    exact ⟨k,by simpa [zsmul_eq_mul] using hk⟩
  choose T hT using he
  refine ⟨(d : ℤ)^2,sq_pos_of_ne_zero hn,fun i j => (d : ℤ) * T i j,fun _ => ?_⟩
  ext i j
  change (↑((d : ℤ)^2) : ℚ) * S i j = ↑((d : ℤ) * T i j)
  rw [Int.cast_pow,Int.cast_mul,hT,pow_two,mul_assoc]

end Variation
end ZilberPink.Coordinates
