import ZilberPink.DiskObstructionResultant
import ZilberPink.DiskObstructionGrowth

/-!
# Estimates for a Taylor expansion in the first variable
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation
variable {n : ℕ} {t : Vec (n+1)} {H B A L : ℝ} {x : Vec n}

def shifted (f : ZPoly (n+1)) (x : Vec n) (z : ℂ) : Polynomial ℂ :=
  (specializeHead (cast (n+1) f) x).taylor z

theorem shifted_eval (f : ZPoly (n+1)) (x : Vec n) (z v : ℂ) :
    (shifted f x z).eval v = MvPolynomial.eval (Fin.cons (v+z) x) (cast (n+1) f) := by
  rw [shifted,taylor_eval,specializeHead,← MvPolynomial.eval_eq_eval_mv_eval']

theorem shifted_degree (f : ZPoly (n+1)) (x : Vec n) (z : ℂ) :
    (shifted f x z).natDegree ≤ (poly f).natDegree := by
  rw [shifted,natDegree_taylor,← poly_map]
  exact natDegree_map_le

theorem shifted_bound {f : ZPoly (n+1)} {R : ℝ} (hr : 0 ≤ R) (hx : x ∈ box (Fin.tail t) R)
    {v : ℂ} (hv : ‖v‖ ≤ R) :
    ‖(shifted f x (t 0)).eval v‖ ≤ size (cast (n+1) f) t R := by
  rw [shifted_eval]
  exact le_size _ hr (box_cons (by simpa using hv) hx)

theorem leading_shift (f : ZPoly (n+1)) (x : Vec n) (z : ℂ) :
    MvPolynomial.eval x (cast n (poly f).leadingCoeff) = (shifted f x z).coeff (poly f).natDegree := by
  let p := specializeHead (cast (n+1) f) x
  rw [← coeff_natDegree,cast_poly_coeff,coeff_eval]
  change p.coeff _ = (p.taylor z).coeff _
  have hd : p.natDegree ≤ (poly f).natDegree := by
    unfold p
    rw [← poly_map]
    exact natDegree_map_le
  rcases hd.lt_or_eq with hd|hd
  · rw [coeff_eq_zero_of_natDegree_lt hd,coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  rw [← hd,coeff_natDegree,← natDegree_taylor p z,coeff_natDegree,leadingCoeff_taylor]

theorem shifted_small (f : ZPoly (n+1)) (hx : x ∈ box (Fin.tail t) (Real.exp (-H)))
    (hf : size (cast (n+1) f) t (Real.exp (-H)) ≤ Real.exp (-L)) (i : ℕ) :
    ‖(shifted f x (t 0)).coeff i‖ ≤ Real.exp ((i:ℝ)*H-L) := by
  have hh := coeff_disk (p:=shifted f x (t 0)) (Real.exp_nonneg _) (fun _ hv => (shifted_bound (Real.exp_nonneg _) hx hv).trans hf) i
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),← Real.exp_add] at hh
  simpa only [sub_eq_add_neg,add_comm] using hh

theorem shifted_unit (f : ZPoly (n+1)) (hx : x ∈ box 0 1) (i : ℕ) :
    ‖(shifted f x 0).coeff i‖ ≤ size (cast (n+1) f) 0 1 :=
  coeff_circle (fun _ hv => shifted_bound (t:=0) zero_le_one hx hv) i

theorem shifted_large (f : ZPoly (n+1)) (hB : 1 ≤ B) (ht : ∀ i, ‖t i‖ ≤ Real.exp B)
    (hx : x ∈ box (Fin.tail t) 1)
    (hf : size (cast (n+1) f) 0 1 ≤ Real.exp (f.totalDegree*A)) (i : ℕ) :
    ‖(shifted f x (t 0)).coeff i‖ ≤ Real.exp (f.totalDegree*(A+4*(n+1)*B)) := by
  have h : 2 ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have hh (j : Fin (n+1)) : 1 + ‖t j - (0 : Vec (n+1)) j‖ ≤ Real.exp (2*B) * 1 := by
    rw [Pi.zero_apply,sub_zero,mul_one,two_mul,Real.exp_add]
    nlinarith [ht j]
  calc
    _ ≤ size (cast (n+1) f) t 1 := coeff_circle (fun _ hv => shifted_bound zero_le_one hx hv) i
    _ ≤ (2*Real.exp (2*B))^((n+1)*f.totalDegree)*size (cast (n+1) f) 0 1 :=
      compare_size zero_lt_one zero_le_one (Real.one_le_exp_iff.mpr (by linarith)) hh _ (cast_degree f).le
    _ ≤ (Real.exp (2*B)*Real.exp (2*B))^((n+1)*f.totalDegree)*Real.exp (f.totalDegree*A) := by
      gcongr
      · exact size_nonneg _ _ zero_le_one
      exact h.trans (Real.exp_le_exp.mpr (by linarith))
    _ = _ := by rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]; push_cast; congr 1; ring

end
end ZilberPink.Precision.DiskObstruction
