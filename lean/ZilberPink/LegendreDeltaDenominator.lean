import ZilberPink.LegendreDeltaInvariant
import ZilberPink.LegendreExceptions
import Mathlib.NumberTheory.Niven

/-!
# Denominators of parameters with integral j-invariant

The monic sextic equation for 16x has coefficients in
the algebraic integers. Permuting the punctures gives
the same bound for 16/x and 16/(1-x).
-/

namespace ZilberPink.Legendre

open Polynomial
noncomputable section

variable {x : ℂ}

theorem integral_scaled_of_j (h₀ : x ≠ 0) (h₁ : x ≠ 1) (hj : IsIntegral ℤ (jInvariant x)) :
    IsIntegral ℤ (16*x) := by
  let O := integralClosure ℤ ℂ
  let z : O := ⟨jInvariant x,hj⟩
  let p : Polynomial O := C 16 * X - C 256
  let u : Polynomial O := X^2-p
  let v : Polynomial O := C z * (X^2 * (C 16-X)^2)
  have hp : p.natDegree ≤ 1 := by unfold p; compute_degree!
  have hv : v.natDegree ≤ 4 := by unfold v; compute_degree!
  have ht : p.natDegree < (X^2 : Polynomial O).natDegree := by rw [natDegree_X_pow]; omega
  have hu : u.Monic := (monic_X_pow _).sub_of_left (degree_lt_degree ht)
  have hd : u.natDegree = 2 := by unfold u; rw [natDegree_sub_eq_left_of_natDegree_lt ht,natDegree_X_pow]
  have he : (u^3-v).Monic := (hu.pow _).sub_of_left (degree_lt_degree (by rw [natDegree_pow,hd]; omega))
  have hh : IsIntegral O (16*x) := by
    refine ⟨u^3-v,he,?_⟩
    simp only [u,p,v,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_ofNat,map_ofNat]
    change ((16*x)^2-(16*(16*x)-256))^3 - jInvariant x * ((16*x)^2*(16-16*x)^2) = 0
    rw [jInvariant]
    field_simp [sub_ne_zero.mpr h₁.symm]
    ring
  exact isIntegral_trans _ hh

theorem integral_reciprocal_of_j (h₀ : x ≠ 0) (h₁ : x ≠ 1) (hj : IsIntegral ℤ (jInvariant x)) :
    IsIntegral ℤ (16/x) := by
  rw [div_eq_mul_inv]
  exact integral_scaled_of_j (inv_ne_zero h₀) (by simpa using h₁) (by rwa [jInvariant_inv h₀ h₁])

theorem integral_complement_of_j (h₀ : x ≠ 0) (h₁ : x ≠ 1) (hj : IsIntegral ℤ (jInvariant x)) :
    IsIntegral ℤ (16/(1-x)) := by
  exact integral_reciprocal_of_j (x := S x) (sub_ne_zero.mpr h₁.symm) (by simpa [S] using h₀)
    (by rwa [jInvariant_S])

end
end ZilberPink.Legendre
