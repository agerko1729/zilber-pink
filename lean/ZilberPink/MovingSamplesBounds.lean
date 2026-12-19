import ZilberPink.AAKScale

/-!
# Affine tests on a moving graph of exponential size

An enlarged penalty allows coordinates of size exp(k^d)
at test budget k. Its inverse is moderate at any precision
above both the test-count exponent and d+1.
-/

namespace ZilberPink.Sampling

open Filter Precision MvPolynomial
noncomputable section

variable {m k d : ℕ} {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

def graphBound (k d : ℕ) : ℝ := Real.exp ((k:ℝ)^d)

theorem graphBound_one (k d : ℕ) : 1 ≤ graphBound k d := Real.one_le_exp (by positivity)

theorem graphBound_pow (k d : ℕ) : graphBound k d ^ k = graphBound k (d+1) := by
  rw [graphBound,graphBound,pow_succ',Real.exp_nat_mul]

theorem moderate_graphBound (hu : Tendsto u l atTop) (hd : (d:ℝ) ≤ g) :
    Moderate l u g (fun a => (graphBound (u a) d:ℂ)) :=
  moderate_of_exp hu hd (.of_forall fun _ => by rw [graphBound,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)])

theorem test_abs_le_exp (hk : 3 ≤ k) (hm : m ≤ k) {p : MvPolynomial (Fin m) ℂ} (hp : p ∈ tests (Fin m) k)
    {x : Fin m → ℂ} (hx : ‖x‖ ≤ graphBound k d) : ‖eval x p‖ ≤ (2 : ℝ) ^ (k ^ 3) * graphBound k (d+1) := by
  have hD := degree_le_of_test hp
  have hr : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hv (i) := (norm_le_pi_norm x i).trans hx
  have hR := graphBound_one k d
  have he (i) : 1 + ‖x i‖ ≤ 2 * graphBound k d := by linarith only [hv i,hR]
  have hR' : 1 ≤ 2 * graphBound k d := by linarith only [hR]
  have ht := (polynomial_eval_bounds p (x := x) (y := x) (E := 0) (C := 2^(k^2))
    hR' le_rfl (by positivity) (coeff_le_of_test hp) (fun i => by linarith [he i]) he (fun _ => by simp)).1
  rw [Fintype.card_fin] at ht
  refine ht.trans ?_
  have hn : k*m + (k^2 + k) ≤ k^3 := by
    nlinarith only [Nat.mul_le_mul_left k hm,Nat.mul_le_mul_right (k^2) hk]
  calc
    _ ≤ ((2 : ℝ)^k)^m * ((2:ℝ)^(k^2) * (2 * graphBound k d)^k) := by
      have hd' : (p.totalDegree : ℝ) ≤ k := by exact_mod_cast hD
      gcongr
      linarith
    _ ≤ _ := by
      rw [mul_pow,graphBound_pow,← mul_assoc ((2:ℝ)^(k^2)),← mul_assoc,← pow_mul,← pow_add,← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (Real.exp_pos _).le

def graphPenalty (m k d : ℕ) (s : ℝ) := penalty m k s / graphBound k (d+1)

theorem graphPenalty_pos (m k d : ℕ) {s : ℝ} (hs : 0 < s) : 0 < graphPenalty m k d s :=
  div_pos (penalty_pos _ _ hs) (Real.exp_pos _)

theorem moderate_inv_graphPenalty (hu : 0 ≤ g ∧ Tendsto u l atTop) (hm : ((5*(2+m) : ℕ) : ℝ) ≤ g)
    (hd : ((d+1:ℕ):ℝ) ≤ g) :
    Moderate l u g (fun a => (graphPenalty m (u a) d (sampleRadius (u a) g) : ℂ)⁻¹) := by
  have h := moderate_inv_penalty hu hm (moderate_inv_sampleRadius hu.2)
  apply ((moderate_graphBound hu.2 hd).mul hu h).of_norm_le
  refine .of_forall fun a => ?_
  rw [graphPenalty,Complex.ofReal_div,inv_div,div_eq_mul_inv]

end
end ZilberPink.Sampling
