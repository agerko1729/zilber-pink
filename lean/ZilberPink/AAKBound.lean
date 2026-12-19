import ZilberPink.HeightTests

/-!
# Normalizing a sum of absolute values of affine tests
-/

namespace ZilberPink.Sampling

open Filter Precision MvPolynomial
noncomputable section

variable {m k : ℕ} {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}

theorem test_abs_le (hk : 3 ≤ k) (hm : m ≤ k) {p : MvPolynomial (Fin m) ℂ} (hp : p ∈ tests (Fin m) k)
    {x : Fin m → ℂ} (hx : ‖x‖ ≤ k) : ‖eval x p‖ ≤ (2 : ℝ) ^ (k ^ 3) := by
  have hD := degree_le_of_test hp
  have hr : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hv (i) := (norm_le_pi_norm x i).trans hx
  have hR : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have ht := (polynomial_eval_bounds p (x := x) (y := x) (E := 0) (C := 2^(k^2))
    hR le_rfl (by positivity) (coeff_le_of_test hp) (fun i => (hv i).trans (by linarith))
    (fun i => by linarith [hv i]) (fun _ => by simp)).1
  rw [Fintype.card_fin] at ht
  refine ht.trans ?_
  have hn : k*m + (k^2 + k*k) ≤ k^3 := by
    nlinarith only [Nat.mul_le_mul_left k hm,Nat.mul_le_mul_right (k^2) hk]
  calc
    _ ≤ ((2 : ℝ)^k)^m * ((2:ℝ)^(k^2) * ((2:ℝ)^k)^k) := by
      have hd' : (p.totalDegree : ℝ) ≤ k := by exact_mod_cast hD
      gcongr
      linarith
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hn

def totalBound (m k : ℕ) : ℝ := 1 + (tests (Fin m) k).ncard * 2^(k^3)

theorem totalBound_pos (m k : ℕ) : 0 < totalBound m k := by unfold totalBound; positivity

theorem moderate_totalBound (hu : 0 ≤ g ∧ Tendsto u l atTop) (hg : ((5*(2+m) : ℕ) : ℝ) ≤ g) :
    Moderate l u g (fun a => (totalBound m (u a) : ℂ)) := by
  have h3 : (↑(3 : ℕ) : ℝ) ≤ g :=
    (Nat.cast_le.mpr (by omega : 3 ≤ 5*(2+m))).trans hg
  have he : Moderate l u g (fun a => (((2 : ℝ)^(u a ^ 3) : ℝ) : ℂ)) := by
    apply moderate_of_exp hu.2 h3
    refine .of_forall fun a => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),← Nat.cast_pow]
    exact two_pow_le_exp _
  have hc := moderate_tests_card (Fin m) hu.2 (by simpa only [Fintype.card_fin] using hg)
  simpa only [totalBound,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_natCast] using
    (moderate_one l u g).add hu (hc.mul hu he)

def penalty (m k : ℕ) (s : ℝ) := s^2 / (2 * totalBound m k)

theorem penalty_pos (m k : ℕ) {s : ℝ} (hs : 0 < s) : 0 < penalty m k s :=
  div_pos (sq_pos_of_pos hs) (mul_pos zero_lt_two (totalBound_pos _ _))

theorem moderate_inv_penalty (hu : 0 ≤ g ∧ Tendsto u l atTop) (hg : ((5*(2+m) : ℕ) : ℝ) ≤ g)
    {s : ℕ → ℝ} (hs : Moderate l u g (fun a => ((s a)⁻¹ : ℂ))) :
    Moderate l u g (fun a => ((penalty m (u a) (s a))⁻¹ : ℂ)) := by
  have h := ((moderate_const hu 2).mul hu (moderate_totalBound hu hg)).mul hu (hs.pow hu 2)
  simpa only [penalty,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat,
    div_eq_mul_inv,mul_inv_rev,inv_inv,inv_pow,Complex.ofReal_inv] using h

end
end ZilberPink.Sampling
