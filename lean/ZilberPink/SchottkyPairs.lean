import ZilberPink.MotionSecant

/-!
# Connecting disjoint pairs of punctures

The distances of the endpoints to the evaluation point
control the length of an edge joining the two pairs.
-/

namespace ZilberPink.Energy.Motion

open Function Set

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

private theorem pair_radii (a : Pair ι) {x : ℂ} (hx : x ∉ range p) :
    ‖x - p a.1.1‖ + ‖x - p a.1.2‖ ≤ 2 * penalty p a x * radius p x ∧
      radius p x ≤ penalty p a x * length p a := by
  have hr := radius_pos p hx
  have hp := one_le_penalty p a hx
  have he := penalty_mul p a hx
  unfold total sq at he
  constructor
  · have ht := mul_le_mul_of_nonneg_left (length_le p a x)
      (mul_nonneg (zero_le_one.trans hp) hr.le)
    have hs := (length_pos p a).trans_le (length_le p a x)
    apply le_of_mul_le_mul_right _ hs
    nlinarith only [he,ht,sq_nonneg (‖x-p a.1.1‖ - ‖x-p a.1.2‖)]
  · apply le_of_mul_le_mul_right _ hr
    nlinarith only [he,pow_le_pow_left₀ hr.le (radius_le p a.1.1 x) 2,sq_nonneg ‖x-p a.1.2‖]

private theorem logs_close {u v R H : ℝ} (hu : 0 < u) (hv : 0 < v) (hH : 0 < H)
    (hu₁ : R ≤ 2 * H * u) (hu₂ : u ≤ 4 * H * R)
    (hv₁ : R ≤ 2 * H * v) (hv₂ : v ≤ 4 * H * R) :
    |Real.log u - Real.log v| ≤ 7 + 2 * Real.log H := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h₁ : R ≤ 2 * H * b) (h₂ : a ≤ 4 * H * R) :
      Real.log a ≤ 7 + 2 * Real.log H + Real.log b := by
    have hm : a ≤ (8 * H^2) * b := by
      exact h₂.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq (by ring))
    have hl := Real.log_le_log ha hm
    rw [Real.log_mul (by positivity) hb.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
    have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)
    norm_num only [Nat.cast_ofNat] at hl
    linarith
  exact abs_le.mpr ⟨by linarith [h v u hv hu hu₁ hv₂],by linarith [h u v hu hv hv₁ hu₂]⟩

theorem exists_comparable_pair (a b : Pair ι) {x : ℂ} (hx : x ∉ range p) :
    ∃ c : Pair ι, (c.1.1 = a.1.1 ∨ c.1.1 = a.1.2) ∧ c.1.2 = b.1.1 ∧
      ∀ t ∈ ({a,b} : Set (Pair ι)), |Real.log (length p t) - Real.log (length p c)| ≤
        7 + 2 * (Real.log (penalty p a x) + Real.log (penalty p b x)) := by
  let H := penalty p a x * penalty p b x
  have ha := one_le_penalty p a hx
  have hb := one_le_penalty p b hx
  have hH : 0 < H := mul_pos (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb)
  have hr := radius_pos p hx
  have hp (t : Pair ι) (ht : t ∈ ({a,b} : Set (Pair ι))) : penalty p t x ≤ H := by
    rcases ht with rfl | ht
    · exact le_mul_of_one_le_right (zero_le_one.trans ha) hb
    · rw [mem_singleton_iff.mp ht]
      exact le_mul_of_one_le_left (zero_le_one.trans hb) ha
  have hdist (t : Pair ι) (ht : t ∈ ({a,b} : Set (Pair ι))) :
      ‖x - p t.1.1‖ + ‖x - p t.1.2‖ ≤ 2 * H * radius p x :=
    (pair_radii p t hx).1.trans (by gcongr; exact hp t ht)
  have hlow (t : Pair ι) (ht : t ∈ ({a,b} : Set (Pair ι))) : radius p x ≤ H * length p t :=
    (pair_radii p t hx).2.trans (mul_le_mul_of_nonneg_right (hp t ht) (length_pos p t).le)
  obtain ⟨i,hi,hl⟩ : ∃ i : ι, (i = a.1.1 ∨ i = a.1.2) ∧ length p a ≤ 2 * dist (p i) (p b.1.1) := by
    by_cases h : length p a ≤ 2 * dist (p a.1.1) (p b.1.1)
    · exact ⟨_,Or.inl rfl,h⟩
    refine ⟨_,Or.inr rfl,?_⟩
    have ht := dist_triangle (p a.1.1) (p b.1.1) (p a.1.2)
    rw [dist_comm (p b.1.1)] at ht
    unfold length at h ⊢
    linarith
  have hi' : i ≠ b.1.1 := by
    intro h
    rw [h,dist_self,mul_zero] at hl
    exact (length_pos p a).not_ge hl
  let c : Pair ι := ⟨(i,b.1.1),hi'⟩
  refine ⟨c,hi,rfl,fun t ht => ?_⟩
  have hc₁ : radius p x ≤ 2 * H * length p c := by
    change length p a ≤ 2 * length p c at hl
    nlinarith only [hlow a (by simp),mul_le_mul_of_nonneg_left hl hH.le]
  have hc₂ : length p c ≤ 4 * H * radius p x := by
    have hu : ‖x-p i‖ ≤ 2 * H * radius p x := by
      rcases hi with hi | hi
      · rw [hi]; linarith [hdist a (by simp),norm_nonneg (x-p a.1.2)]
      · rw [hi]; linarith [hdist a (by simp),norm_nonneg (x-p a.1.1)]
    have hv := length_le p c x
    change length p c ≤ ‖x - p i‖ + ‖x - p b.1.1‖ at hv
    linarith [hdist b (by simp),norm_nonneg (x-p b.1.2)]
  have ht₁ : radius p x ≤ 2 * H * length p t := by linarith [hlow t ht]
  have ht₂ : length p t ≤ 4 * H * radius p x := by
    linarith [length_le p t x,hdist t ht,length_pos p t]
  rw [← Real.log_mul (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne']
  exact logs_close (length_pos p t) (length_pos p c) hH ht₁ ht₂ hc₁ hc₂

end ZilberPink.Energy.Motion
