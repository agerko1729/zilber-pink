import ZilberPink.FineRootEstimate
import ZilberPink.HeightPartial

/-!
# Height of a root with no assumption of monicity

Heights are divided by the field degree. The bound
uses the height of each coefficient and the degree.
-/

namespace ZilberPink.Precision.HeightLE

variable {K : Type} [Field K] [NumberField K] {z : K} {m h : ℕ}

theorem iff_mulHeight : HeightLE z h ↔ Height.mulHeight₁ z ≤ (2:ℝ)^(h * Module.finrank ℚ K) := by
  rw [← Real.log_le_log_iff (Height.mulHeight₁_pos _) (by positivity),Real.log_pow,Nat.cast_mul]
  rfl

theorem of_recurrence (hm : 0 < m) (c : ℕ → K) (hc : ∀ i < m, HeightLE (c i) h)
    (he : z^m = ∑ i ∈ Finset.range m, c i * z^i) : HeightLE z (m*(1+h)) := by
  apply iff_mulHeight.mpr
  refine (ProjectiveHeight.mulHeight₁_of_recurrence hm c he).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  let d := Module.finrank ℚ K
  have ht : (m:ℝ) ≤ 2^m := by
    have h := Nat.choose_le_two_pow m 1
    rw [Nat.choose_one_right] at h
    exact_mod_cast h
  have hp : (∏ i ∈ Finset.range m, Height.mulHeight₁ (c i)) ≤ ((2:ℝ)^(h*d))^m := by
    calc
      _ ≤ ∏ _ ∈ Finset.range m, (2:ℝ)^(h*d) :=
        Finset.prod_le_prod (fun _ _ => Height.mulHeight₁_nonneg _) fun i hi => iff_mulHeight.mp (hc i (Finset.mem_range.mp hi))
      _ = _ := by simp
  calc
    _ ≤ ((2:ℝ)^m)^d * ((2:ℝ)^(h*d))^m := mul_le_mul (pow_le_pow_left₀ (by positivity) ht _) hp (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add]; congr 1; unfold d; ring

theorem of_root {p : Polynomial K} (hp : p ≠ 0) (hd : p.natDegree ≤ m) (hc : ∀ i, HeightLE (p.coeff i) h)
    (hz : p.eval z = 0) : HeightLE z (m*(1+(h+h))) := by
  let n := p.natDegree
  have hn : 0 < n := by
    by_contra! hn
    have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    rw [he,Polynomial.eval_C] at hz
    exact hp (he.trans (by rw [hz,Polynomial.C_0]))
  have ht : p.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  let c := fun i => -(p.coeff n)⁻¹ * p.coeff i
  have hb : HeightLE (p.coeff n)⁻¹ h := by simpa only [HeightLE,Height.logHeight₁_inv] using hc n
  have he : z^n = ∑ i ∈ Finset.range n, c i * z^i := by
    rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ] at hz
    change (∑ i ∈ Finset.range n, p.coeff i*z^i) + p.coeff n*z^n = 0 at hz
    simp only [c,mul_assoc,← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left hz,neg_mul_neg,← mul_assoc,inv_mul_cancel₀ ht,one_mul]
  exact (of_recurrence hn c (fun i _ => hb.neg.mul (hc i)) he).mono (Nat.mul_le_mul_right _ hd)

end ZilberPink.Precision.HeightLE
