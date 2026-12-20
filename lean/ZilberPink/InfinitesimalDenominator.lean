import ZilberPink.InfinitesimalSpecialization

/-!
# Specializing a normalized residue with a nonvanishing denominator
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] {φ ψ : K →+* ℂ} {d : Fin r → ℤ} {m : ℤ}

theorem Specializes.ratio (h : Specializes φ ψ) {a b : K} {q : ℚ}
    (he : φ a = φ b * q) : ψ a = ψ b * q := by
  have hn : (q.den:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have ht : φ (a*(q.den:K)) = φ (b*(q.num:K)) := by
    simp only [map_mul,map_natCast,map_intCast,he,Rat.cast_def,mul_assoc,div_mul_cancel₀ _ hn]
  rw [Rat.cast_def,← mul_div_assoc,eq_div_iff hn]
  simpa only [map_mul,map_natCast,map_intCast] using h.eq ht

private theorem scaled (T : Matrix (Fin r) (Fin r) K) (e : K) (n : ℕ)
    (φ : K →+* ℂ) (he : φ e ≠ 0) :
    φ ((scalar (Fin r) (e*n) - T).det) =
      φ (e^r) * ((φ e)⁻¹ • T.map φ).charpoly.eval (n:ℂ) := by
  have ht : φ.mapMatrix (scalar (Fin r) (e*n) - T) =
      φ e • (scalar (Fin r) (n:ℂ) - (φ e)⁻¹ • T.map φ) := by
    rw [map_sub,smul_sub,smul_smul,mul_inv_cancel₀ he,one_smul]
    congr 1
    ext i j
    simp only [scalar_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,diagonal_apply,smul_eq_mul]
    split_ifs <;> simp
  rw [φ.map_det,ht,det_smul,Fintype.card_fin,map_pow,eval_charpoly]

theorem Specializes.spectrum_scaled (h : Specializes φ ψ) {T : Matrix (Fin r) (Fin r) K} {e : K}
    (hφ : φ e ≠ 0) (hψ : ψ e ≠ 0) (hT : UnitSpectrum ((φ e)⁻¹ • T.map φ)) :
    UnitSpectrum ((ψ e)⁻¹ • T.map ψ) := by
  obtain ⟨q,hq⟩ := rational_characteristic hT
  apply spectrum_of_charpoly hT
  apply Polynomial.eq_of_infinite_eval_eq
  apply (infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨n,rfl⟩
  have ht : ((φ e)⁻¹ • T.map φ).charpoly.eval (n:ℂ) = ((q.eval (n:ℚ):ℚ):ℂ) := by
    rw [← hq,← map_natCast (algebraMap ℚ ℂ) n,Polynomial.eval_map_apply]
    rfl
  have he := scaled T e n φ hφ
  rw [ht] at he
  have hs := h.ratio he
  rw [scaled T e n ψ hψ,map_pow] at hs
  exact (mul_left_cancel₀ (pow_ne_zero _ hψ) hs).trans ht.symm

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
