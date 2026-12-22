import ZilberPink.QuadraticSum.Error

/-!
# A lower bound from nonnegative coefficients

A nonpositive constant term and a power saving in the error
force a positive main term on a scale polynomial in q.
-/

namespace ZilberPink.QuadraticSum
open Real
noncomputable section

variable {s P C N t u M q H : ℝ} {f : ℕ → ℝ}

private theorem one_le_W (h1 : f 1 = 1) (hf : ∀ n, 0 < n → 0 ≤ f n) (s : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ W f s x := by
  rw [weighted,←show term f s 1 = 1 by simp [term,h1]]
  refine Finset.single_le_sum ?_ (mem_D.mpr ⟨by norm_num,by simpa using hx⟩)
  exact fun n hn => mul_nonneg (hf _ (mem_D.mp hn).1) (by positivity)

theorem Estimate.lower (h : Estimate f s P C N t u) {ε : ℝ} (hε : ε ≤ 1/8) (hs : 1-ε/64 ≤ s)
    (hu : u ≤ -(1/16)) (hC : C ≤ 0) (hM : 1 ≤ M) (hq : 1 ≤ q) (hH : 0 ≤ H)
    (hN : N ≤ M*q^2) (hP : P ≤ M*q^(ε/2)*H) (h1 : f 1 = 1) (hf : ∀ n, 0 < n → 0 ≤ f n) :
    1 ≤ 4*M^2*q^ε*H := by
  let T := 2*M*q^2
  let X := T^(16:ℝ)
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hq)
  have hX : 1 ≤ X := one_le_rpow hT (by norm_num)
  have he : N*X^u ≤ 1/2 := by
    calc
      _ ≤ (M*q^2)*X^(-(1/16:ℝ)) :=
        mul_le_mul hN (rpow_le_rpow_of_exponent_le hX hu) (by positivity) (by positivity)
      _ = 1/2 := by
        unfold X
        rw [←rpow_mul (by positivity),show (16:ℝ)*(-(1/16)) = -1 by norm_num,rpow_neg_one]
        unfold T
        field_simp
  have hb : X^(1-s) ≤ 2*M*q^(ε/2) := by
    apply (rpow_le_rpow_of_exponent_le hX (show 1-s ≤ ε/64 by linarith)).trans
    unfold X
    rw [←rpow_mul (by positivity),show (16:ℝ)*(ε/64) = ε/4 by ring]
    unfold T
    rw [mul_rpow (by positivity) (by positivity),←rpow_natCast_mul (by positivity),
      show (2:ℕ)*(ε/4) = ε/2 by push_cast;ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ 2*M by linarith) (show ε/4 ≤ 1 by linarith)
  have ht := (abs_le.mp (h.error X hX)).2
  have hl : 1/2 ≤ P*X^(1-s) := by linarith only [he,ht,hC,one_le_W h1 hf s hX]
  have hp := hl.trans (mul_le_mul hP hb (by positivity) (by positivity))
  rw [show q^ε = q^(ε/2)*q^(ε/2) by rw [←rpow_add (by positivity),add_halves]]
  linarith only [hp]

/-- Generic hypotheses for the single varying function. -/
structure Quadratic (f : ℕ → ℝ) (q : ℝ) : Prop where
  period_size : 1 ≤ q
  bound : Bounded f q
  norm : ∀ n, |f n| ≤ 1
  at_one : f 1 = 1
  sign : ∀ n, 0 < n → 0 ≤ conv 1 f n
  pos : 0 < L f 1

theorem conv_one (f g : ℕ → ℝ) : conv f g 1 = f 1 * g 1 := by simp [conv]

theorem one_factor {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/8) (hs : 1-ε/64 ≤ s) (ht : s < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℝ) (f : ℕ → ℝ), Quadratic f q → 0 ≤ L f s →
      1 ≤ A*q^ε*L f 1 := by
  have hz := zeta_estimate (by linarith) ht
  let M := 5*(scale s)^2
  have hN := scale_large ht
  have hM : scale s ≤ M := by unfold M;nlinarith
  have hM' : 1 ≤ M := hz.one.trans hM
  refine ⟨4*M^2,by positivity,fun q f h hL => ?_⟩
  have hq := h.period_size
  have he := hz.step (factor_estimate h.norm h.bound hq (by linarith) ht)
    (v:= -(7/16)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  apply he.lower hε' hs (by norm_num) (mul_nonpos_of_nonpos_of_nonneg (nonpos_Z (by linarith) ht) hL)
    hM' hq h.pos.le _ _ (by simp [conv_one,h.at_one]) h.sign
  · rw [show 5*(scale s*(scale s*q)) = M*q by unfold M;ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  apply mul_le_mul_of_nonneg_right _ h.pos.le
  exact ((le_abs_self _).trans (hz.leading.trans hM)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_rpow hq (by positivity)))

variable {g : ℕ → ℝ} {v : ℝ}

/-- Fix one function with a zero at s. This kills the constant
term in the expansion of the four-factor convolution. -/
theorem four_factors {ε : ℝ} (hε' : ε ≤ 1/8) (hs : 1-ε/64 ≤ s) (ht : s < 1)
    (hg : Quadratic g v) (hz : L g s = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℝ) (f : ℕ → ℝ), Quadratic f q → Bounded (f*g) (q*v) →
      (∀ n, 0 < n → 0 ≤ conv (conv (conv 1 f) g) (f*g) n) →
      1 ≤ A*q^ε*L f 1 := by
  have h₀ : 0 < s := by linarith
  have hv := hg.period_size
  have hN := scale_large ht
  have hn : 0 < 1-s := by linarith
  have hL := hg.pos
  let A := 125*(scale s)^4*v^2
  let B := (1-s)⁻¹*L g 1*(scale s+2)*v^(1-s)
  let M := max 1 (max A B)
  have hM : 1 ≤ M := le_max_left ..
  have hA : A ≤ M := (le_max_left ..).trans (le_max_right ..)
  have hB : B ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨4*M^2,by positivity,fun q f hf hb hsign => ?_⟩
  have hq := hf.period_size
  have hqv : 1 ≤ q*v := one_le_mul_of_one_le_of_one_le hq hv
  have hpos := hf.pos
  have hfg (n : ℕ) : |(f*g) n| ≤ 1 := by
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_one₀ (hf.norm n) (abs_nonneg _) (hg.norm n)
  have he₁ := (zeta_estimate h₀ ht).step (factor_estimate hf.norm hf.bound hq h₀ ht)
    (v:= -(7/16)) h₀.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have he₂ := he₁.step (factor_estimate hg.norm hg.bound hv h₀ ht)
    (v:= -(3/16)) h₀.le (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  have he := he₂.step (factor_estimate hfg hb hqv h₀ ht)
    (v:= -(1/16)) h₀.le (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
  apply he.lower hε' hs le_rfl (by simp [hz]) hM hq hpos.le _ _
    (by simp [conv_one,hf.at_one,hg.at_one]) hsign
  · refine le_trans (b:=A*q^2) ?_ (mul_le_mul_of_nonneg_right hA (sq_nonneg q))
    unfold A
    exact le_of_eq (by ring)
  have he' := (le_abs_self (L (f*g) 1)).trans (leading_small hfg hb hqv h₀ ht)
  rw [mul_rpow (by positivity) (by positivity)] at he'
  calc
    _ ≤ ((1-s)⁻¹*L f 1*L g 1)*((scale s+2)*(q^(1-s)*v^(1-s))) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ = B*q^(1-s)*L f 1 := by unfold B;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hB
      (rpow_le_rpow_of_exponent_le hq (by linarith)) (by positivity) (by positivity)) hpos.le

end
end ZilberPink.QuadraticSum
