import ZilberPink.ACOJets
import ZilberPink.ACOLocal

/-!
# Growth of polynomial evaluations on the vertical family
-/

namespace ZilberPink.Coordinates.Radial

open Filter Set MvPolynomial
open scoped Topology

variable {d k : ℕ} {S : Set (Vec d × ℂ)} {D : Vec d × ℂ → ℂ}

private theorem norm_eval_le (p : MvPolynomial (Fin d) ℂ) (x : Vec d)
    {R : ℝ} (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) :
    ‖eval x p‖ ≤ (∑ e ∈ p.support, ‖p.coeff e‖) * R ^ p.totalDegree := by
  rw [eval_eq,Finset.sum_mul]
  apply norm_sum_le_of_le
  intro e he
  rw [norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ i ∈ e.support, R ^ e i := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun i _ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
    _ = R ^ (∑ i ∈ e.support, e i) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ _ := pow_le_pow_right₀ hR (le_totalDegree he)

theorem Family.polynomial_bound (h : Family S D) (a : Vec d) (p : MvPolynomial (Fin (d+1)) ℂ) :
    ∃ C : ℝ, ∀ u ∈ S, 1 ≤ ‖u.1-a‖ → ‖value p u‖ ≤ C * ‖u.1-a‖^p.totalDegree := by
  obtain ⟨B,hB,hb⟩ := h.bound
  let A := (1+B)*(2+‖a‖)
  refine ⟨(∑ e ∈ p.support, ‖p.coeff e‖) * A ^ p.totalDegree,fun u hu ht => ?_⟩
  have hl : 1 + ‖u.1‖ ≤ (2+‖a‖)*‖u.1-a‖ := by
    have hh := norm_add_le (u.1-a) a
    rw [sub_add_cancel] at hh
    nlinarith [norm_nonneg a]
  have h₁ : 1 + ‖u.1‖ ≤ A*‖u.1-a‖ := by
    apply hl.trans
    rw [show A*‖u.1-a‖ = (1+B)*((2+‖a‖)*‖u.1-a‖) by rw [mul_assoc]]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h₂ : ‖u.2‖ ≤ A*‖u.1-a‖ := by
    refine (hb u hu).trans ?_
    rw [show A*‖u.1-a‖ = (1+B)*((2+‖a‖)*‖u.1-a‖) by rw [mul_assoc]]
    exact mul_le_mul (by linarith) hl (by positivity) (by positivity)
  rw [mul_assoc,← mul_pow]
  apply norm_eval_le p (Fin.cons u.2 u.1) (by linarith [norm_nonneg u.1])
  intro i
  refine Fin.cases h₂ (fun j => ?_) i
  exact (norm_le_pi_norm _ j).trans (by linarith)

theorem Family.small_at_infinity (h : Family S D) (a : Vec d) (p : MvPolynomial (Fin (d+1)) ℂ)
    (hk : p.totalDegree < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ u ∈ S, R < ‖u.1-a‖ → ‖value p u‖ ≤ ε * ‖u.1-a‖^k := by
  obtain ⟨C,hC⟩ := h.polynomial_bound a p
  refine ⟨max 1 (C/ε),fun u hu ht => ?_⟩
  have h₁ := (le_max_left 1 (C/ε)).trans ht.le
  have h₂ := (div_le_iff₀ hε).mp ((le_max_right 1 (C/ε)).trans ht.le)
  calc
    _ ≤ C * ‖u.1-a‖^p.totalDegree := hC u hu h₁
    _ ≤ (‖u.1-a‖*ε) * ‖u.1-a‖^p.totalDegree := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = ε * ‖u.1-a‖^(p.totalDegree+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hk) hε.le

end ZilberPink.Coordinates.Radial
