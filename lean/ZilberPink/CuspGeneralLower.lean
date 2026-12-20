import ZilberPink.RatioLogRate
import ZilberPink.CuspBranchesLower

/-!
# Dominating fixed powers of the logarithm separation factor
-/

namespace ZilberPink.Legendre.CuspGeneral

open Filter CM Delta Set CuspBalance CuspBranches RatioLog
open scoped Topology
noncomputable section

open AtInfinity

theorem principal_gain (C : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, C * rate n^k < ‖modulus n‖ := by
  obtain ⟨D,hD,_,hp⟩ := estimate_domain 768
  filter_upwards [hp,exp_gain Real.pi_pos (C+D) k] with n hn he
  have hd := le_mul_of_one_le_right hD (one_le_pow₀ (n:=k) (rate_one n))
  change |‖modulus n‖ - _| ≤ D at hn
  linarith only [he,hd,(abs_le.mp hn).1]

variable {I : Type} [Fintype I] {d e : I → ℕ} {p q a b : ℕ}

theorem monomial (h : Below d e p q a b) (A : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → ‖modulus n‖ ≤ x*y →
      A*rate n^k * (x^a*y^b) < envelope d e p q x y := by
  obtain ⟨N,_,hN⟩ := h.bound
  filter_upwards [principal_gain (A^N) (k*N)] with n hn x y hx hy hxy
  apply lt_of_pow_lt_pow_left₀ N (envelope_pos d e p q (by linarith) (by linarith)).le
  rw [mul_pow,mul_pow,← pow_mul]
  exact (mul_lt_mul_of_pos_right (hn.trans_le hxy) (by positivity)).trans_le (hN x y hx hy)

def RateSmall (d e : I → ℕ) (p q : ℕ) (f : ℂ → ℂ → ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x y : ℂ, ‖modulus n‖ ≤ size x * size y →
    A*rate n^k * ‖f x y‖ < envelope d e p q (size x) (size y)

private theorem small_zero : RateSmall d e p q (fun _ _ => 0) := by
  intro _ _ _
  refine .of_forall fun _ x y _ => ?_
  rw [norm_zero,mul_zero]
  exact envelope_pos _ _ _ _ (size_pos x) (size_pos y)

private theorem small_add {f g : ℂ → ℂ → ℂ} (hf : RateSmall d e p q f) (hg : RateSmall d e p q g) :
    RateSmall d e p q (fun x y => f x y + g x y) := by
  intro A hA k
  filter_upwards [hf (2*A) (by positivity) k,hg (2*A) (by positivity) k] with n hf hg x y hxy
  have hr := rate_pos n
  have h := mul_le_mul_of_nonneg_left (norm_add_le (f x y) (g x y)) (show 0 ≤ A*rate n^k by positivity)
  linarith only [h,hf x y hxy,hg x y hxy]

private theorem small_sum {J : Type} (s : Finset J) (f : J → ℂ → ℂ → ℂ) (hf : ∀ i, RateSmall d e p q (f i)) :
    RateSmall d e p q (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (small_zero (d:=d) (e:=e) (p:=p) (q:=q))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using small_add (hf i) ih

private theorem small_term {i j : ℕ} {c : ℂ} (h : c ≠ 0 → Below d e p q i j) :
    RateSmall d e p q (fun x y => c*(x^i*y^j)) := by
  by_cases hc : c = 0
  · simpa [hc] using (small_zero (d:=d) (e:=e) (p:=p) (q:=q))
  intro A hA k
  filter_upwards [monomial (h hc) (A*‖c‖) k] with n hn x y hxy
  have hr := rate_pos n
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  apply lt_of_le_of_lt _ (hn _ _ (one_le_size x) (one_le_size y) hxy)
  rw [show A*rate n^k*(‖c‖*(‖x‖^i*‖y‖^j)) = (A*‖c‖)*rate n^k*(‖x‖^i*‖y‖^j) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size x) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_size y) _) (by positivity) (pow_nonneg (size_pos x).le _)) (by positivity)

theorem lower_small {R : Bivar} (h : Lower d e p q R) : RateSmall d e p q (value R) := by
  have he : value R = fun x y => ∑ i : Fin (R.natDegree+1), ∑ j : Fin (innerDegree R+1),
      (R.coeff i.val).coeff j.val * (x^i.val*y^j.val) := by
    funext x y
    exact value_eq_sum _ _ R le_rfl (degree_le_inner R) _ _
  rw [he]
  exact small_sum _ _ fun i => small_sum _ _ fun j => small_term (h i.val j.val)

end
end ZilberPink.Legendre.CuspGeneral
