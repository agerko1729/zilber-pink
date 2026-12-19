import ZilberPink.DiskObstructionBox
import ZilberPink.DiskObstructionMahler

/-!
# Multiplicative comparison on a polydisk

Assign one argument to each factor of a
product. Replace the arguments by a common
one, a coordinate at a time.
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates Separation

def linear (t : ℂ) (R : ℝ) : Polynomial ℂ := C t + C (R:ℂ)*X

theorem linear_degree (t : ℂ) (R : ℝ) : (linear t R).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

theorem linear_eval (t : ℂ) (R : ℝ) (z : ℂ) : (linear t R).eval z = t + R*z := by simp [linear]

variable {ι : Type*} (s : Finset ι) {d : ℕ} {R : ℝ}

theorem different_disk (f : ι → Polynomial ℂ) (hd : ∑ i ∈ s, (f i).natDegree ≤ d)
    {t : ℂ} (hr : 0 < R) {A : ℝ} (h : ∀ z : ℂ, ‖z-t‖ ≤ R → ∏ i ∈ s, ‖(f i).eval z‖ ≤ A)
    {x : ι → ℂ} (hx : ∀ i ∈ s, ‖x i-t‖ ≤ R) :
    ∏ i ∈ s, ‖(f i).eval (x i)‖ ≤ (8:ℝ)^d*A := by
  let g := fun i => (f i).comp (linear t R)
  let y := fun i => (x i-t)/(R:ℂ)
  have hd' : ∑ i ∈ s, (g i).natDegree ≤ d := le_trans (Finset.sum_le_sum fun i _ =>
    natDegree_comp_le.trans (mul_le_of_le_one_right (Nat.zero_le _) (linear_degree _ _))) hd
  have he (i) : (g i).eval (y i) = (f i).eval (x i) := by
    rw [show g i = (f i).comp (linear t R) from rfl,eval_comp,linear_eval]
    have hh : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold y
    congr 1
    field_simp
    ring
  simp_rw [← he]
  refine different_points s g hd' (fun z hz => ?_) (fun i hi => ?_)
  · simp_rw [g,eval_comp,linear_eval]
    apply h
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hz
  unfold y
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact (div_le_one hr).mpr (hx i hi)

theorem different_box {n : ℕ} (p : ι → JetRing n) (t : Vec n) (hr : 0 < R)
    (hd : ∑ i ∈ s, (p i).totalDegree ≤ d) {A : ℝ} (h : ∀ z ∈ box t R, ∏ i ∈ s, ‖MvPolynomial.eval z (p i)‖ ≤ A)
    (x : ι → Vec n) (hx : ∀ i ∈ s, x i ∈ box t R) :
    ∏ i ∈ s, ‖MvPolynomial.eval (x i) (p i)‖ ≤ (8:ℝ)^(n*d)*A := by
  induction n generalizing A with
  | zero =>
    simp only [show ∀ i, x i = t from fun _ => Subsingleton.elim _ _,zero_mul,pow_zero,one_mul]
    exact h _ (fun _ => by simp [hr.le])
  | succ n ih =>
    let f := fun i => specializeHead (p i) (Fin.tail (x i))
    have he (i) (z : ℂ) : (f i).eval z = MvPolynomial.eval (Fin.cons z (Fin.tail (x i))) (p i) :=
      (MvPolynomial.eval_eq_eval_mv_eval' _ _ _).symm
    have hh (z : ℂ) (hz : ‖z-t 0‖ ≤ R) : ∏ i ∈ s, ‖(f i).eval z‖ ≤ (8:ℝ)^(n*d)*A := by
      simp_rw [he,← head_eval]
      refine ih (fun i => fixHead (p i) z) (Fin.tail t)
        ((Finset.sum_le_sum (fun i _ => head_degree (p i) z)).trans hd) ?_ _ (fun i hi k => hx i hi k.succ)
      intro w hw
      simp_rw [head_eval]
      exact h _ (box_cons hz hw)
    have h' := different_disk s f ((Finset.sum_le_sum (fun i _ => specialize_degree (p i) _)).trans hd)
      hr hh (fun i hi => hx i hi 0)
    simp only [he,Fin.cons_self_tail,← mul_assoc,← pow_add] at h'
    simpa [Nat.succ_mul,add_comm] using h'

theorem product_size {n : ℕ} (p : ι → JetRing n) (t : Vec n) (hr : 0 < R) (hd : ∑ i ∈ s, (p i).totalDegree ≤ d) :
    ∏ i ∈ s, size (p i) t R ≤ (8:ℝ)^(n*d)*size (∏ i ∈ s, p i) t R := by
  choose x hx he using fun i => size_attains (p i) t hr.le
  simp_rw [← he]
  refine different_box s p t hr hd (fun z hz => ?_) x (fun i _ => hx i)
  simpa only [map_prod,norm_prod] using le_size (∏ i ∈ s, p i) hr.le hz

end
end ZilberPink.Precision.DiskObstruction
