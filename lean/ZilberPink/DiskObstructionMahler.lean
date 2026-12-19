import ZilberPink.DiskObstructionCircle

/-!
# A product on the disk controls the factors at separate points
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

theorem eval_le_mahler (p : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖p.eval z‖ ≤ (4:ℝ)^p.natDegree * p.mahlerMeasure := by
  let d := p.natDegree
  have hc (i : ℕ) : ‖p.coeff i‖ ≤ (2:ℝ)^d * p.mahlerMeasure :=
    (p.norm_coeff_le_choose_mul_mahlerMeasure i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow d i) p.mahlerMeasure_nonneg)
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (d+1), ‖p.coeff i*z^i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range (d+1), (2:ℝ)^d*p.mahlerMeasure := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (hc i)
    _ = (d+1:ℕ)*((2:ℝ)^d*p.mahlerMeasure) := by simp
    _ ≤ (2:ℝ)^d*((2:ℝ)^d*p.mahlerMeasure) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) p.mahlerMeasure_nonneg)
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=d))
    _ = _ := by rw [← mul_assoc,← mul_pow]; norm_num [d]

theorem mahler_le_upper {p : Polynomial ℂ} {A : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ A) :
    p.mahlerMeasure ≤ (2:ℝ)^p.natDegree * A := by
  have hn := (norm_nonneg _).trans (h 0 (by simp))
  calc
    _ ≤ p.sum (fun _ x => ‖x‖) := mahlerMeasure_le_sum_norm_coeff _
    _ = ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖ := sum_over_range _ (by simp)
    _ ≤ ∑ _ ∈ Finset.range (p.natDegree+1), A := Finset.sum_le_sum fun i _ => coeff_circle h i
    _ = (p.natDegree+1:ℕ)*A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=p.natDegree))) hn

variable {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)

theorem mahler_prod : (∏ i ∈ s, f i).mahlerMeasure = ∏ i ∈ s, (f i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.prod_insert ha,mahlerMeasure_mul,ih]

theorem different_points {d : ℕ} (hd : ∑ i ∈ s, (f i).natDegree ≤ d)
    {A : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 1 → ∏ i ∈ s, ‖(f i).eval z‖ ≤ A)
    {x : ι → ℂ} (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    ∏ i ∈ s, ‖(f i).eval (x i)‖ ≤ (8:ℝ)^d*A := by
  let p := ∏ i ∈ s, f i
  have hp (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ A := by
    rw [show p = ∏ i ∈ s, f i from rfl,Polynomial.eval_prod,norm_prod]
    exact h z hz
  have hA := (norm_nonneg _).trans (hp 0 (by simp))
  have hm := (mahler_le_upper hp).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) ((natDegree_prod_le s f).trans hd)) hA)
  calc
    _ ≤ ∏ i ∈ s, ((4:ℝ)^(f i).natDegree * (f i).mahlerMeasure) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => eval_le_mahler _ (hx i hi))
    _ = (4:ℝ)^(∑ i ∈ s, (f i).natDegree) * p.mahlerMeasure := by
      rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← mahler_prod]
    _ ≤ (4:ℝ)^d*((2:ℝ)^d*A) := mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) hm p.mahlerMeasure_nonneg (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow]; norm_num

end
end ZilberPink.Precision.DiskObstruction
