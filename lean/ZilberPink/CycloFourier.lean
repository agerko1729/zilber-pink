import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Algebra.Order.Round

/-!
# Orthogonality at a primitive root of unity
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {p : ℕ} {ζ : ℂ}

theorem sum_pow_zero {z : ℂ} (hz : z^p = 1) (h : z ≠ 1) :
    ∑ i : Fin p, z^(i:ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have he := geom_sum_mul z p
  rw [hz,sub_self,mul_eq_zero] at he
  exact he.resolve_right (sub_ne_zero.mpr h)

variable (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
include hζ hp

private theorem orthogonal (j k : Fin p) :
    ∑ i : Fin p, ((ζ^(j:ℕ))*(starRingEnd ℂ) (ζ^(k:ℕ)))^(i:ℕ) = if j = k then (p:ℂ) else 0 := by
  have he (j : Fin p) : (ζ^(j:ℕ))^p = 1 := by rw [pow_right_comm,hζ.pow_eq_one,one_pow]
  have hk : (ζ^(k:ℕ))*(starRingEnd ℂ) (ζ^(k:ℕ)) = 1 := by
    rw [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one (he k) hp.ne']
    simp
  split_ifs with h
  · subst j
    rw [hk]
    simp
  apply sum_pow_zero
  · rw [mul_pow,← map_pow,he j,he k,map_one,mul_one]
  intro hh
  have hv := right_ne_zero_of_mul (hk.trans_ne one_ne_zero)
  exact h (Fin.ext (hζ.pow_inj j.isLt k.isLt (mul_right_cancel₀ hv (hh.trans hk.symm))))

def spectrum (ζ : ℂ) (a : Fin p → ℝ) (i : Fin p) : ℂ := ∑ j, (a j:ℂ)*(ζ^(j:ℕ))^(i:ℕ)

theorem parseval (a : Fin p → ℝ) :
    ∑ i, ‖spectrum ζ a i‖^2 = (p:ℝ)*∑ j, (a j)^2 := by
  have he (i : Fin p) : ((‖spectrum ζ a i‖^2:ℝ):ℂ) =
      ∑ j : Fin p, ∑ k : Fin p, (a j:ℂ)*(a k:ℂ)*(ζ^(j:ℕ)*(starRingEnd ℂ) (ζ^(k:ℕ)))^(i:ℕ) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',spectrum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul,Complex.conj_ofReal,map_pow,mul_pow]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonal hζ hp]
  simp [mul_ite,pow_two,mul_comm]

end
end ZilberPink.CycloSpecialization
