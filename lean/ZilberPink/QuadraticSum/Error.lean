import ZilberPink.QuadraticSum.Summation
import Mathlib.Analysis.PSeries

/-!
# A finite convolution estimate

Write the partial sum of the first factor at s as P x^(1-s) + C
plus an error. Convolution by g multiplies P by the sum of g at
1 and C by the sum at s. Use the absolute sums only up to √x.
-/

namespace ZilberPink.QuadraticSum
open Finset Real
noncomputable section

private theorem term_dilate (g : ℕ → ℝ) (s : ℝ) {x : ℝ} {i : ℕ} (hx : 0 ≤ x) (hi : 0 < i) :
    term g s i * (x/i)^(1-s) = x^(1-s)*term g 1 i := by
  have h : (0:ℝ) < i := Nat.cast_pos.mpr hi
  have he : (i:ℝ)^(-s) / (i:ℝ)^(1-s) = (i:ℝ)^(-(1:ℝ)) := by
    rw [←rpow_sub h]
    congr 1
    ring
  unfold term
  rw [div_rpow hx h.le,←he]
  ring

private theorem sum_dilate (g : ℕ → ℝ) (P C s a : ℝ) :
    (∑ i ∈ D a, term g s i * (P*(a*a/i)^(1-s)+C)) =
      P*(a*a)^(1-s)*W g 1 a+C*W g s a := by
  rw [weighted,weighted,mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := term_dilate g s (mul_self_nonneg a) (mem_D.mp hi).1
  rw [mul_add,mul_left_comm,h]
  ring

private theorem weighted_error (f : ℕ → ℝ) {F : ℝ → ℝ} {s a B : ℝ}
    (ha : 0 < a) (h : ∀ x, a ≤ x → |F x| ≤ B) :
    |∑ i ∈ D a, term f s i * F (a*a/i)| ≤ mass f s a * B := by
  rw [mass_eq,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply h
  obtain ⟨hi,hl⟩ := mem_D.mp hi
  exact (le_div_iff₀ (Nat.cast_pos.mpr hi)).mpr (mul_le_mul_of_nonneg_left hl ha.le)

theorem approximate (f g : ℕ → ℝ) {P C p c s a B E H : ℝ} (ha : 0 < a)
    (hf : ∀ x, a ≤ x → |W f s x - (P*x^(1-s)+C)| ≤ B)
    (hg : ∀ x, a ≤ x → |W g s x - c| ≤ E)
    (hp : |W g 1 a - p| ≤ H) :
    |W (conv f g) s (a*a) - (P*p*(a*a)^(1-s) + C*c)| ≤
      mass g s a * B + mass f s a * (2*E) + |P| * (a*a)^(1-s)*H + |C| * E := by
  let F := fun x : ℝ => W f s x - (P*x^(1-s)+C)
  let G := fun x : ℝ => W g s x - W g s a
  have hG (x : ℝ) (hx : a ≤ x) : |G x| ≤ 2*E := by
    rw [show G x = (W g s x - c) - (W g s a - c) by unfold G;ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hg x hx) (hg a le_rfl))
  have he : W (conv f g) s (a*a) - (P*p*(a*a)^(1-s) + C*c) =
      (∑ i ∈ D a, term g s i * F (a*a/i)) + (∑ i ∈ D a, term f s i * G (a*a/i)) +
      P*(a*a)^(1-s)*(W g 1 a - p)+C*(W g s a - c) := by
    rw [hyperbola _ _ _ ha]
    unfold F G
    simp only [mul_sub,sum_sub_distrib,sum_dilate]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_add_le _ _).trans (add_le_add (weighted_error _ ha hf) (weighted_error _ ha hG))
    rw [abs_mul,abs_mul,abs_of_nonneg (rpow_nonneg (mul_self_nonneg a) _)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg _ le_rfl) (abs_nonneg _)

/-- The main coefficients, and bounds for the mass and error.
All implied constants are dominated by N. -/
structure Estimate (f : ℕ → ℝ) (s P C N t u : ℝ) : Prop where
  one : 1 ≤ N
  leading : |P| ≤ N
  constant : |C| ≤ N
  mass_bound : ∀ x, 1 ≤ x → mass f s x ≤ N*x^t
  error : ∀ x, 1 ≤ x → |W f s x - (P*x^(1-s)+C)| ≤ N*x^u

/-- Bounds on a factor with cancellation at s and at 1. -/
structure Factor (g : ℕ → ℝ) (s p c M : ℝ) : Prop where
  one : 1 ≤ M
  leading : |p| ≤ M
  constant : |c| ≤ M
  mass_bound : ∀ x, 1 ≤ x → mass g s x ≤ M*x^(1-s)
  error : ∀ x, 1 ≤ x → |W g s x - c| ≤ M*x^(-s)
  error_one : ∀ x, 1 ≤ x → |W g 1 x - p| ≤ M*x^(-(1:ℝ))

variable {f g : ℕ → ℝ} {s P C p c N M t u v : ℝ}

private theorem combine {a : ℝ} (ha : 1 ≤ a) (hN : 0 ≤ N) (hM : 0 ≤ M) (h : t+u ≤ v) :
    (N*a^t)*(M*a^u) ≤ N*M*a^v := by
  rw [mul_mul_mul_comm,←rpow_add (zero_lt_one.trans_le ha)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ha h) (mul_nonneg hN hM)

private theorem square {a : ℝ} (ha : 0 < a) (v : ℝ) : (a*a)^v = a^(2*v) := by
  rw [two_mul,rpow_add ha,mul_rpow ha.le ha.le]

theorem Estimate.step (h : Estimate f s P C N t u) (h' : Factor g s p c M)
    (hs : 0 ≤ s) (hu : u ≤ 0)
    (h₁ : u+(1-s) ≤ 2*v) (h₂ : t-s ≤ 2*v) (h₃ : 2*(1-s)-1 ≤ 2*v) (h₄ : -s ≤ 2*v) :
    Estimate (conv f g) s (P*p) (C*c) (5*(N*M)) (t+(1-s)) v := by
  have hN : 0 < N := zero_lt_one.trans_le h.one
  have hM : 0 < M := zero_lt_one.trans_le h'.one
  have h5 : N*M ≤ 5*(N*M) := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨(one_le_mul_of_one_le_of_one_le h.one h'.one).trans h5,?_,?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.leading h'.leading (abs_nonneg _) hN.le).trans h5
  · rw [abs_mul]
    exact (mul_le_mul h.constant h'.constant (abs_nonneg _) hN.le).trans h5
  · intro x hx
    apply (conv_mass ..).trans
    refine (mul_le_mul (h.mass_bound _ hx) (h'.mass_bound _ hx) (mass_nonneg ..) (by positivity)).trans ?_
    exact (combine hx hN.le hM.le le_rfl).trans (mul_le_mul_of_nonneg_right h5 (by positivity))
  intro x hx
  let a := sqrt x
  have ha : 1 ≤ a := (by simpa using (sqrt_le_sqrt hx) : 1 ≤ sqrt x)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have he : x = a*a := (mul_self_sqrt (zero_le_one.trans hx)).symm
  have hm {b y : ℝ} (hb : b ≤ 0) (hy : a ≤ y) : y^b ≤ a^b :=
    rpow_le_rpow_of_nonpos ha' hy hb
  have hf y (hy : a ≤ y) := (h.error y (ha.trans hy)).trans
    (mul_le_mul_of_nonneg_left (hm hu hy) hN.le)
  have hg y (hy : a ≤ y) := (h'.error y (ha.trans hy)).trans
    (mul_le_mul_of_nonneg_left (hm (neg_nonpos.mpr hs) hy) hM.le)
  rw [he]
  apply (approximate f g ha' hf hg (h'.error_one _ ha)).trans
  rw [square ha',square ha']
  let T := N*M*a^(2*v)
  have e₁ : mass g s a * (N*a^u) ≤ T := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (h'.mass_bound _ ha) (by positivity)).trans (combine ha hN.le hM.le h₁)
  have e₂ : mass f s a * (M*a^(-s)) ≤ T := by
    refine (mul_le_mul_of_nonneg_right (h.mass_bound _ ha) (by positivity)).trans ?_
    exact combine ha hN.le hM.le (by linarith only [h₂])
  have e₃ : |P| * a^(2*(1-s))*(M*a^(-(1:ℝ))) ≤ T := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.leading (by positivity)) (by positivity)).trans ?_
    exact combine ha hN.le hM.le (by linarith only [h₃])
  have e₄ : |C| * (M*a^(-s)) ≤ T := by
    rw [←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h.constant hM.le)
      (rpow_le_rpow_of_exponent_le ha h₄) (by positivity) (by positivity)
  unfold T at e₁ e₂ e₃ e₄
  linarith only [e₁,e₂,e₃,e₄]

end
end ZilberPink.QuadraticSum

/-!
# Convolution estimates below the pole at one
-/

namespace ZilberPink.QuadraticSum
open Real
noncomputable section

variable {s x q : ℝ} {g : ℕ → ℝ}

/-- Common majorant for the constants at any fixed exponent below one. -/
def scale (s : ℝ) := 3+(1-s)⁻¹+|Z s|

theorem scale_large (hs : s < 1) : 3 ≤ scale s := by
  unfold scale
  have : 0 < 1-s := sub_pos.mpr hs
  linarith [inv_pos.mpr this,abs_nonneg (Z s)]

theorem zeta_estimate (hs : 0 < s) (ht : s < 1) :
    Estimate 1 s (1-s)⁻¹ (Z s) (scale s) (1-s) (-s) := by
  have ht' := sub_pos.mpr ht
  have ha := inv_pos.mpr ht'
  have hN := scale_large ht
  have he (x : ℝ) (hx : 1 ≤ x) :
      |W 1 s x - ((1-s)⁻¹*x^(1-s)+Z s)| ≤ x^(-s) := by
    rw [sub_add_eq_sub_sub,inv_mul_eq_div]
    exact error_Z_sharp hs ht hx
  refine ⟨by linarith,?_,?_,?_,fun x hx =>
    (he _ hx).trans (le_mul_of_one_le_left (by positivity) (by linarith))⟩
  · rw [abs_of_pos ha,scale]
    linarith [abs_nonneg (Z s)]
  · unfold scale
    linarith
  intro x hx
  rw [mass,show (fun n : ℕ => |(1:ℕ → ℝ) n|) = 1 by ext;simp]
  have hh := (abs_le.mp (he x hx)).2
  have hj := rpow_le_rpow_of_exponent_le hx (show -s ≤ 1-s by linarith)
  have hz := nonpos_Z hs ht
  have hv : 0 ≤ |Z s| * x^(1-s) := by positivity
  unfold scale
  linarith [rpow_nonneg (zero_le_one.trans hx) (1-s)]

theorem abs_mass_one (h : ∀ n, |g n| ≤ 1) (s x : ℝ) : mass g s x ≤ mass 1 s x := by
  apply W_mono
  intro n _
  simpa using h n

theorem leading_bound (h : ∀ n, |g n| ≤ 1) (hb : Bounded g q) (hq : 1 ≤ q)
    (hs : 0 < s) : |L g s| ≤ 3*q := by
  have he := error_L hb hs (x:=1) le_rfl
  simp only [W,Nat.floor_one,Finset.Icc_self,Finset.sum_singleton,Nat.cast_one,one_rpow,mul_one] at he
  have hu := abs_sub_abs_le_abs_sub (L g s) (g 1)
  rw [abs_sub_comm] at he
  linarith [h 1]

theorem factor_estimate (h : ∀ n, |g n| ≤ 1) (hb : Bounded g q) (hq : 1 ≤ q)
    (hs : 0 < s) (ht : s < 1) : Factor g s (L g 1) (L g s) (scale s*q) := by
  have hN := scale_large ht
  have hh : 3*q ≤ scale s*q := mul_le_mul_of_nonneg_right hN (by positivity)
  have hh' : 2*q ≤ scale s*q := by linarith
  refine ⟨by linarith,(leading_bound h hb hq zero_lt_one).trans hh,
    (leading_bound h hb hq hs).trans hh,?_,?_,?_⟩
  · intro x hx
    refine ((abs_mass_one h _ _).trans ((zeta_estimate hs ht).mass_bound _ hx)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hq) (by positivity)
  · intro x hx
    exact (error_L hb hs hx).trans (mul_le_mul_of_nonneg_right hh' (by positivity))
  intro x hx
  exact (error_L hb zero_lt_one hx).trans (mul_le_mul_of_nonneg_right hh' (by positivity))

/-- For the term at one a much smaller bound is available. -/
theorem leading_small (h : ∀ n, |g n| ≤ 1) (hb : Bounded g q) (hq : 1 ≤ q)
    (hs : 0 < s) (ht : s < 1) : |L g 1| ≤ (scale s+2)*q^(1-s) := by
  have he := error_L hb zero_lt_one hq
  rw [rpow_neg_one,mul_assoc,mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hq)),mul_one,abs_sub_comm] at he
  have hc : mass g 1 q ≤ mass g s q := by
    unfold mass W
    apply Finset.sum_le_sum
    intro n hn
    have : (1:ℝ) ≤ n := by exact_mod_cast (mem_D.mp hn).1
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le this (neg_le_neg ht.le)) (abs_nonneg _)
  have hu := abs_sub_abs_le_abs_sub (L g 1) (W g 1 q)
  have hv := (abs_le_mass g 1 q).trans (hc.trans
    ((abs_mass_one h s q).trans ((zeta_estimate hs ht).mass_bound q hq)))
  linarith [one_le_rpow hq (sub_nonneg.mpr ht.le)]

end
end ZilberPink.QuadraticSum

/-!
# Positivity of the value at one

A nonnegative convolution bounded below by one on the squares
has unbounded weighted sums at exponent 1/2. A nonpositive leading
coefficient would bound these sums by the constant plus the
bounded remainder.
-/

namespace ZilberPink.QuadraticSum
open Real Finset Filter
noncomputable section

private theorem unbounded {f : ℕ → ℝ} (hf : ∀ n, 0 < n → 0 ≤ f n)
    (hs : ∀ n, 0 < n → 1 ≤ f (n*n)) (A : ℝ) : ∃ x : ℝ, 1 ≤ x ∧ A < W f (1/2) x := by
  obtain ⟨n,hn⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop A).exists
  let g := fun i : ℕ => (i+1)*(i+1)
  have hg : Function.Injective g := by
    intro i j h
    unfold g at h
    nlinarith
  have he (i : ℕ) : 1/(i+1:ℝ) ≤ term f (1/2) (g i) := by
    have hu : 0 < (i:ℝ)+1 := by positivity
    unfold term g
    push_cast
    rw [mul_rpow hu.le hu.le,←rpow_add hu,show -(1/2:ℝ)+ -(1/2:ℝ) = -1 by norm_num,rpow_neg_one,one_div]
    exact le_mul_of_one_le_left (by positivity) (hs _ (by omega))
  refine ⟨g n,by exact_mod_cast (show 1 ≤ g n from Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)),?_⟩
  apply hn.trans_le
  rw [weighted]
  apply (sum_le_sum (fun i _ => he i)).trans
  rw [←sum_image hg.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · rintro _ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [mem_D,Nat.cast_le]
    have hv : i+1 ≤ n+1 := Nat.add_le_add_right (mem_range.mp hi).le 1
    exact ⟨Nat.mul_pos (Nat.zero_lt_succ i) (Nat.zero_lt_succ i),Nat.mul_le_mul hv hv⟩
  exact fun i hi _ => mul_nonneg (hf i (mem_D.mp hi).1) (by positivity)

variable {g : ℕ → ℝ} {q : ℝ}

/-- No quantitative estimate on the period is needed here. -/
theorem L_pos_one (h : ∀ n, |g n| ≤ 1) (hb : Bounded g q) (hq : 1 ≤ q)
    (hf : ∀ n, 0 < n → 0 ≤ conv 1 g n) (hs : ∀ n, 0 < n → 1 ≤ conv 1 g (n*n)) :
    0 < L g 1 := by
  have hu := zeta_estimate (s:=1/2) (by norm_num) (by norm_num)
  have hv := factor_estimate h hb hq (s:=1/2) (by norm_num) (by norm_num)
  have he := hu.step hv (v:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_contra! hp
  obtain ⟨x,hx,hh⟩ := unbounded hf hs (Z (1/2)*L g (1/2)+5*(scale (1/2)*(scale (1/2)*q)))
  have ht := (abs_le.mp (he.error x hx)).2
  rw [rpow_zero,mul_one] at ht
  have hk : (1-1/2:ℝ)⁻¹*L g 1*x^(1-(1/2:ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hp) (by positivity)
  linarith only [hh,ht,hk]

end
end ZilberPink.QuadraticSum
