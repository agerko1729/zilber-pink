import ZilberPink.ClusterData
import ZilberPink.CycloDiscriminant
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reversing two integral approximations at infinity
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

theorem reverse_eval_zero {f : Polynomial ℤ} {x : ℂ} (hx : x ≠ 0) :
    (poly f.reverse).eval x⁻¹ = 0 ↔ (poly f).eval x = 0 := by
  letI := invertibleOfNonzero hx
  rw [poly,poly,eval_map,eval_map,← invOf_eq_inv]
  exact eval₂_reverse_eq_zero_iff _ _ _

theorem reverse_eval_ne (f : Polynomial ℤ) (hf : f ≠ 0) : (poly f.reverse).eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero,poly,coeff_map,coeff_reverse,revAt_le (Nat.zero_le _),tsub_zero]
  exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)

theorem reverse_coprime {f g : Polynomial ℤ} (hf : f ≠ 0) (h : IsCoprime (realPoly f) (realPoly g)) :
    IsCoprime (realPoly f.reverse) (realPoly g.reverse) := by
  have he (q : Polynomial ℤ) (t : ℂ) : aeval t (realPoly q) = (poly q).eval t := by
    rw [aeval_def,← eval_map,realPoly_map]
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _] at h ⊢
  intro t
  rw [he,he]
  rcases eq_or_ne t 0 with rfl|ht
  · exact Or.inl (reverse_eval_ne f hf)
  have hh := h t⁻¹
  simp only [he,ne_eq,← reverse_eval_zero (f:=f) (inv_ne_zero ht),← reverse_eval_zero (f:=g) (inv_ne_zero ht),inv_inv] at hh
  exact hh

theorem reverse_bound {f : Polynomial ℤ} {A : ℝ} (h : Bounds A 1 (poly f)) : Bounds A 1 (poly f.reverse) := by
  intro i
  rw [poly,coeff_map,coeff_reverse,← coeff_map]
  exact h _

theorem reverse_degree {f : Polynomial ℤ} (hf : f ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (he : (poly f).eval x = 0) : f.reverse.natDegree ≠ 0 := by
  have hn : poly f.reverse ≠ 0 := by
    intro h
    exact reverse_eval_ne f hf (by simp [h])
  have hd := natDegree_pos_of_eval₂_root hn (RingHom.id ℂ) ((reverse_eval_zero hx).mpr he) (fun _ h => h)
  rw [degree_poly] at hd
  exact hd.ne'

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
