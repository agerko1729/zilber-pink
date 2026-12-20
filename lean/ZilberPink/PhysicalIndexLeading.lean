import ZilberPink.InfinitesimalDegrees
import Mathlib.LinearAlgebra.Lagrange

/-!
# Leading terms and interpolation for the splitting profile
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {d : Fin r → ℤ} {n m : ℤ} {A B : PolMat r}

def top (d : Fin r → ℤ) (n : ℤ) : PolMat r →ₗ[ℂ] Mat r where
  toFun Q i j := (Q i j).coeff (n+d i-d j).toNat
  map_add' _ _ := Matrix.ext fun _ _ => Polynomial.coeff_add ..
  map_smul' _ _ := Matrix.ext fun _ _ => Polynomial.coeff_smul ..

private theorem coeff_product {f g : Polynomial ℂ}
    (hf : f ≠ 0 → (f.natDegree:ℤ) ≤ m) (hg : g ≠ 0 → (g.natDegree:ℤ) ≤ n) :
    (f*g).coeff (m+n).toNat = f.coeff m.toNat * g.coeff n.toNat := by
  by_cases h : f = 0
  · simp [h]
  by_cases k : g = 0
  · simp [k]
  have := hf h
  have := hg k
  rw [show (m+n).toNat = m.toNat + n.toNat by omega]
  exact Polynomial.coeff_mul_add_eq_of_natDegree_le (by omega) (by omega)

theorem top_mul (h : Profile d m A) (k : Profile d n B) :
    top d (m+n) (A*B) = top d m A * top d n B := by
  ext i j
  change (∑ l, A i l * B l j).coeff _ = _
  rw [Polynomial.finsetSum_coeff,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show m+n+d i-d j = (m+d i-d l)+(n+d l-d j) by omega]
  exact coeff_product (h i l) (k l j)

theorem top_poles (P : Finset ℂ) : (polePolynomial P).coeff P.card = 1 := by
  unfold polePolynomial
  rw [← Polynomial.natDegree_finsetProd_X_sub_C_eq_card (s := P) (f := id)]
  exact Polynomial.monic_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C t)

theorem top_derivative (h : Profile d 0 A) :
    top d (P.card-1) (polePolynomial P • derivative A) =
      LogDegree.indices d * top d 0 A - top d 0 A * LogDegree.indices d := by
  ext i j
  change (polePolynomial P * (A i j).derivative).coeff _ = _
  rw [Matrix.sub_apply,LogDegree.indices,diagonal_mul,mul_diagonal,
    show (P.card:ℤ)-1+d i-d j = P.card + (0-1+d i-d j) by omega,
    coeff_product (f := polePolynomial P) (g := (A i j).derivative) (m := P.card) (n := 0-1+d i-d j)
      (fun _ => by exact_mod_cast PlaneFlag.denominator_degree P) (h.deriv i j),
    Int.toNat_natCast,top_poles,one_mul]
  by_cases hk : d j < d i
  · let k := (0-1+d i-d j).toNat
    have he : k+1 = (0+d i-d j).toNat := by unfold k; omega
    have hc : (k:ℂ)+1 = (d i:ℂ)-d j := by
      exact_mod_cast (show (k:ℤ)+1 = d i-d j by unfold k; omega)
    change (A i j).derivative.coeff k = _
    rw [Polynomial.coeff_derivative,hc,he]
    change _ = (d i:ℂ) * (A i j).coeff _ - (A i j).coeff _ * (d j:ℂ)
    ring
  rw [Polynomial.coeff_derivative,profile_iff.mp h i j _ (by omega),zero_mul]
  by_cases he : d i = d j
  · rw [he,mul_comm,sub_self]
  have ht : top d 0 A i j = 0 := profile_iff.mp h i j _ (by omega)
  rw [ht,mul_zero,zero_mul,sub_zero]

theorem trace_interpolation (h : Profile d (P.card-1) A) :
    (top d (P.card-1) A).trace = ∑ t ∈ P, (evaluate A t).trace / poles (P.erase t) t := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hk : (A i i).degree < P.card := by
    by_cases hz : A i i = 0
    · simp [hz]
    rw [Polynomial.degree_eq_natDegree hz]
    exact_mod_cast (show (A i i).natDegree < P.card by have := h i i hz; omega)
  change (A i i).coeff _ = _
  rw [show ((P.card:ℤ)-1+d i-d i).toNat = P.card-1 by omega]
  exact Lagrange.coeff_eq_sum (s := P) (v := id) Function.injective_id.injOn hk

end
end ZilberPink.Fuchsian.Physical
