import ZilberPink.ACQString
import ZilberPink.ACQLength

/-!
# Sharp Hodge norm estimates on a unipotent string

A string with l+1 positions contributes exponent l−2j
to the squared Hodge norm at position j. The estimate
is uniform throughout any fixed vertical strip.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open DiskMetric Matrix HodgeSum

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {B A : Mat r} {K : ℝ} {z : ℂ}

private theorem sq_start (hB : Polarized w a Q B) (hz : 1 ≤ z.im) (hk : |z.re| ≤ K)
    {l : ℕ} (hl : 0 < l) (v : Vec r) :
    sq w a Q B v ≤ (4+2*K^2)*z.im*sq (w+1) (label a) (polar Q) (elliptic z B) (shorten A l v) := by
  let T := sq (w+1) (label a) (polar Q) (elliptic z B) (shorten A l v)
  have hT : 0 ≤ T := DiskMetric.sq_nonneg (elliptic_polarized hB (zero_lt_one.trans_le hz)) _
  have h₁ := sq_left hB (zero_lt_one.trans_le hz) (shorten A l v)
  have h₂ := sq_right hB hz hk (shorten A l v)
  change sq w a Q B (left (shorten A l v)) * z.im ≤ T at h₁
  change sq w a Q B (right (shorten A l v)) ≤ (1+K^2)*z.im*T at h₂
  rw [shorten,left_append] at h₁
  rw [shorten,right_append,sq_smul,norm_neg,Complex.norm_natCast] at h₂
  have hd := (le_mul_of_one_le_right (DiskMetric.sq_nonneg hB _) hz).trans h₁
  have ha : sq w a Q B (A.mulVec v) ≤ (1+K^2)*z.im*T :=
    (le_mul_of_one_le_left (DiskMetric.sq_nonneg hB _) (one_le_pow₀ (by exact_mod_cast hl))).trans h₂
  have he : A.mulVec v + (-1:ℂ) • diff A 1 v = v := by
    rw [diff_succ A 0,diff_zero,neg_one_smul]
    abel
  have hb := sq_sum hB (A.mulVec v) ((-1:ℂ) • diff A 1 v)
  rw [he,sq_smul,norm_neg,norm_one,one_pow,one_mul] at hb
  change sq w a Q B v ≤ (4+2*K^2)*z.im*T
  nlinarith only [hd,ha,hb,le_mul_of_one_le_left hT hz]

theorem Shift.string_bound (h : Shift w a Q H A) {v : Vec r} (hv : star v = v)
    {l j : ℕ} (hl : diff A (l+1) v = 0) (hj : j ≤ l) (K : ℝ) :
    ∃ b C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, b < z.im → |z.re| ≤ K →
      sq w a Q (H z) (diff A j v) ≤ C * z.im ^ ((l:ℤ) - 2*j) := by
  induction l generalizing r w j with
  | zero =>
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    have he : A.mulVec v = v := by simpa only [diff_succ,diff_zero,sub_eq_zero] using hl
    obtain ⟨b,C,hC,hb⟩ := h.invariant_bound hv he
    exact ⟨b,C,hC,fun z hz _ => by simpa [hj'] using hb z hz⟩
  | succ l ih =>
    let u := shorten A (l+1) v
    have hu : star u = u := shorten_real h.real hv _
    have hd : diff (liftShift A) (l+1) u = 0 := shorten_zero hl
    cases j with
    | zero =>
      obtain ⟨b,C,hC,hb⟩ := ih h.tensor hu hd (Nat.zero_le l)
      refine ⟨max 1 b,(4+2*K^2)*C,by positivity,fun z hz hk => ?_⟩
      have hz' : 1 ≤ z.im := (le_max_left _ _).trans hz.le
      have hp := zero_lt_one.trans_le hz'
      have hh := hb z ((le_max_right _ _).trans_lt hz) hk
      simp only [diff_zero,Nat.cast_zero,mul_zero,sub_zero] at hh ⊢
      refine (sq_start (A := A) (h.horizontal _ hp).1 hz' hk (Nat.succ_pos l) v).trans ?_
      refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
      rw [Nat.cast_succ,zpow_add_one₀ hp.ne']
      ring
    | succ j =>
      obtain ⟨b,C,hC,hb⟩ := ih h.tensor hu hd (Nat.le_of_succ_le_succ hj)
      refine ⟨max 1 b,C,hC,fun z hz hk => ?_⟩
      have hp := zero_lt_one.trans ((le_max_left _ _).trans_lt hz)
      have hh := hb z ((le_max_right _ _).trans_lt hz) hk
      have ht := (sq_left (h.horizontal _ hp).1 hp (diff (liftShift A) j u)).trans hh
      rw [show u = shorten A (l+1) v from rfl,diff_shorten,left_append] at ht
      refine le_of_mul_le_mul_right (ht.trans_eq ?_) hp
      rw [mul_assoc,← zpow_add_one₀ hp.ne']
      congr 2
      omega

end ZilberPink.Coordinates.WeightEstimate
