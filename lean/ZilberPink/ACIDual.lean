import ZilberPink.ABMMetric
import ZilberPink.TorusReal

/-!
# A vector and its Weil dual

For two nearby Hodge metrics the sum of the
squared lengths of a real vector and its central
Weil dual has small variation.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix
open scoped ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r}

noncomputable def dual (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (v : Vec r) :=
  (torusOperator w a B Complex.I).mulVec v

noncomputable def sq (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) :=
  MetricCompact.quadratic (weilForm w a Q B)

private noncomputable def coeff (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (B : Mat r) (u v : Vec r) := (star u ⬝ᵥ (weilForm w a Q B).mulVec v).re

theorem sq_pos (hB : Polarized w a Q B) {v : Vec r} (hv : v ≠ 0) : 0 < sq w a Q B v :=
  (Complex.lt_def.mp ((weil_posDef hB).dotProduct_mulVec_pos hv)).1

theorem sq_nonneg (hB : Polarized w a Q B) (v : Vec r) : 0 ≤ sq w a Q B v := by
  by_cases hv : v = 0
  · simp [sq,MetricCompact.quadratic,hv]
  exact (sq_pos hB hv).le

theorem dual_real (hB : Polarized w a Q B) {v : Vec r} (hv : star v = v) : star (dual w a B v) = dual w a B v := by
  let T := torusOperator w a B Complex.I
  have he : star (T.mulVec v) = (T.map (starRingEnd ℂ)).mulVec (star v) :=
    funext fun i => (starRingEnd ℂ).map_mulVec T v i
  change star (T.mulVec v) = T.mulVec v
  rw [he,show T.map (starRingEnd ℂ) = T from torusOperator_conj hB _,hv]

private theorem coeff_swap (hB : Polarized w a Q B) (u v : Vec r) :
    coeff w a Q B u v = coeff w a Q B v u := by
  have hh : (weilForm w a Q B).IsHermitian := (weil_posDef hB).1
  unfold coeff
  rw [star_dotProduct,star_mulVec,hh.eq,← dotProduct_mulVec]
  rfl

private theorem coeff_eq {u : Vec r} (hu : star u = u) (v : Vec r) :
    coeff w a Q B u v = (pairing Q (dual w a B v) u).re := by
  simp only [coeff,hu,weilForm,← mulVec_mulVec,dotProduct_transpose_mulVec,dual,pairing_eq_dotProduct]

private theorem coeff_dual (hB : Polarized w a Q B) {u : Vec r} (hu : star u = u) (v : Vec r) :
    coeff w a Q B u (dual w a B v) = (pairing Q u v).re := by
  rw [coeff_eq hu,dual,dual,mulVec_mulVec,← torusOperator_mul w a B hB.basis,Complex.I_mul_I,
    show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num,torusOperator_real w a B hB.basis (-1) (by norm_num),
    smul_mulVec,one_mulVec]
  apply congrArg Complex.re
  unfold pairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [hB.parity i j]
  push_cast
  ac_rfl

theorem sq_dual (hB : Polarized w a Q B) {v : Vec r} (hv : star v = v) :
    sq w a Q B (dual w a B v) = sq w a Q B v :=
  (coeff_dual hB (dual_real hB hv) v).trans (coeff_eq hv v).symm

private theorem coeff_sub_left (s t v : Vec r) :
    coeff w a Q B (s-t) v = coeff w a Q B s v - coeff w a Q B t v := by
  simp only [coeff,star_sub,sub_dotProduct,Complex.sub_re]

private theorem coeff_sub_right (v s t : Vec r) :
    coeff w a Q B v (s-t) = coeff w a Q B v s - coeff w a Q B v t := by
  simp only [coeff,mulVec_sub,dotProduct_sub,Complex.sub_re]

private theorem coeff_double_left (s v : Vec r) :
    coeff w a Q B (s+s) v = 2 * coeff w a Q B s v := by
  simp only [coeff,star_add,add_dotProduct,Complex.add_re,two_mul]

private theorem coeff_double_right (v s : Vec r) :
    coeff w a Q B v (s+s) = 2 * coeff w a Q B v s := by
  simp only [coeff,mulVec_add,dotProduct_add,Complex.add_re,two_mul]

private theorem square (v : Vec r) : sq w a Q B v = coeff w a Q B v v := rfl

variable (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    (h : ∀ v : Vec r, star v = v → sq w a Q C v ≤ 5/4 * sq w a Q B v)

include hB hC h

theorem reverse_bound (v : Vec r) (hv : star v = v) : 3/4 * sq w a Q B v ≤ sq w a Q C v := by
  let s := dual w a C v
  let t := dual w a B v
  have ht : star t = t := dual_real hB hv
  have hx : coeff w a Q C t s = sq w a Q B v := (coeff_dual hC ht v).trans (coeff_eq hv v).symm
  have hb := h t ht
  have hc := sq_nonneg hC (s-t)
  rw [show sq w a Q B t = _ from sq_dual hB hv] at hb
  rw [square,coeff_sub_left,coeff_sub_right,coeff_sub_right,coeff_swap hC s t,hx,
    ← square,← square,show sq w a Q C s = _ from sq_dual hC hv] at hc
  linarith only [hb,hc]

theorem paired_bound (v : Vec r) (hv : star v = v) :
    sq w a Q C v + sq w a Q C (dual w a B v) ≤ 21/10 * sq w a Q B v := by
  let s := dual w a C v
  let t := dual w a B v
  have hs : star s = s := dual_real hC hv
  have ht : star t = t := dual_real hB hv
  have hx : coeff w a Q C t s = sq w a Q B v := (coeff_dual hC ht v).trans (coeff_eq hv v).symm
  have hy : coeff w a Q B s t = sq w a Q C v := (coeff_dual hB hs v).trans (coeff_eq hv v).symm
  have hh := reverse_bound hB hC h (s-t) (by rw [star_sub,hs,ht])
  have h₁ := reverse_bound hB hC h (s+s-t) (by rw [star_sub,star_add,hs,ht])
  have h₂ := h (s+s-t-t-t) (by simp only [star_sub,star_add,hs,ht])
  simp only [square,coeff_sub_left,coeff_sub_right,coeff_double_left,coeff_double_right,
    coeff_swap hC s t,hx,coeff_swap hB t s,hy] at hh h₁ h₂
  simp only [← square,show sq w a Q C s = _ from sq_dual hC hv,
    show sq w a Q B t = _ from sq_dual hB hv] at hh h₁ h₂
  change sq w a Q C v + sq w a Q C t ≤ _
  linarith only [hh,h₁,h₂,sq_nonneg hB v]

end ZilberPink.Coordinates.DiskMetric
