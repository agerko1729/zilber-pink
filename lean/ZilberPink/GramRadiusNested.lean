import ZilberPink.GramRadiusMoment

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy MeasureTheory Metric
variable (D : Disk) {f g : ℂ → ℝ}

def shrink (D : Disk) : ℕ → Disk
  | 0 => D
  | k+1 => shrink (half D) k

theorem shrink_subset (k : ℕ) : (shrink D k).region ⊆ D.region := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih => exact (ih (half D)).trans (half_subset D)

theorem shrink_region (k : ℕ) : (shrink D k).region = closedBall D.center (D.radius/2^k) := by
  induction k generalizing D with
  | zero => simp [Disk.region,shrink]
  | succ k ih =>
    rw [shrink,ih]
    simp only [half,pow_succ',div_div]

def mean (f : ℂ → ℝ) := ∫ x, f x ∂D.prob

variable (hf : ∀ z ∈ D.region, DifferentiableAt ℝ f z)
    (hg : ContinuousOn g D.region) (hb : ∀ z ∈ D.region, ‖fderiv ℝ f z‖ ≤ g z)
include hf hg hb

private theorem recurrence (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t*|mean D f - mean (shrink D k) f|/32 + t*first D g ≤ (k+1)*t^2+second D g := by
  induction k generalizing D with
  | zero =>
    rw [shrink,sub_self,abs_zero,mul_zero,zero_div,zero_add,Nat.cast_zero,zero_add,one_mul]
    have h : 0 ≤ quadratic D g (t/2) := integral_nonneg fun x => sq_nonneg _
    rw [moments _ _ hg] at h
    linarith only [h,sq_nonneg t]
  | succ k ih =>
    have h := ih (half D) (fun z hz => hf z (half_subset D hz)) (hg.mono (half_subset D))
      (fun z hz => hb z (half_subset D hz))
    have ha : |mean (half D) f - mean D f| ≤ 32*first D g := by
      refine (lens_deviation (by norm_num : (0:ℝ) ≤ 4) (quarter D)
        (D.integrable fun z hz => (hf z hz).continuousAt.continuousWithinAt)).trans ?_
      refine (mul_le_mul_of_nonneg_left (D.mean_variation hf hg hb) (by norm_num)).trans_eq ?_
      unfold first
      ring
    rw [abs_sub_comm] at ha
    rw [shrink,Nat.cast_succ]
    have he := mul_le_mul_of_nonneg_left (abs_sub_le (mean D f) (mean (half D) f) (mean (shrink (half D) k) f)) ht
    linarith only [he,h,mul_le_mul_of_nonneg_left ha ht,deficit D g hg t]

/-- The loss grows with the square root of the number of halvings. -/
theorem nested (k : ℕ) :
    |mean D f - mean (shrink D k) f| ≤ 64*Real.sqrt ((k+1)*(∫ x in D.region, g x^2)) := by
  let a := |mean D f - mean (shrink D k) f|/64
  let b : ℝ := k+1
  have ha : 0 ≤ a := by unfold a;positivity
  have hk : 0 < b := by unfold b;positivity
  have h₀ : 0 ≤ first D g := mul_nonneg D.pos.le (integral_nonneg_of_ae
    (D.carried.mono fun z hz => (norm_nonneg _).trans (hb z hz)))
  have h := recurrence D hf hg hb k (div_nonneg ha hk.le)
  have he : 2*(a/b)*a ≤ b*(a/b)^2+second D g := by
    have hm := mul_nonneg (div_nonneg ha hk.le) h₀
    unfold a b at h hm ⊢
    linarith only [h,hm]
  have he' : a^2 / b ≤ second D g := by
    rw [← sub_le_iff_le_add'] at he
    convert he using 1
    field_simp
    ring
  have hq := Real.sqrt_le_sqrt ((div_le_iff₀ hk).mp (he'.trans (second_le D g)))
  rw [Real.sqrt_sq ha,mul_comm] at hq
  change _ / 64 ≤ Real.sqrt ((k+1)*_) at hq
  linarith only [hq]

end
end ZilberPink.GramRadius
