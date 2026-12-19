import ZilberPink.StringGrowthInvariant
import ZilberPink.StringGrowthShorten

/-!
# Uniform propagation of all sharp exponents on a nilpotent string

The constant depends only on the string length and the strip width.
The boundary height, the variation, and the ambient lattice may vary.
The estimate at position zero uses the same tensor computation as in
`ACQEstimate`.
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

theorem string_transfer (K : ℝ) (hK : 1 ≤ K) (l : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
      {H : ℂ → Mat r} {A : Mat r}, Shift w a Q H A →
      ∀ {v : Vec r}, star v = v → diff A (l+1) v = 0 → ∀ {s L : ℝ}, 1 < s → 0 ≤ L →
      (∀ z : ℂ, z.im = s → |z.re| ≤ K → ∀ j ≤ l, sq w a Q (H z) (diff A j v) ≤ L*z.im^((l:ℤ)-2*j)) →
      ∀ z : ℂ, s ≤ z.im → |z.re| ≤ K → ∀ j ≤ l, sq w a Q (H z) (diff A j v) ≤ C*L*z.im^((l:ℤ)-2*j) := by
  induction l with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro r a w Q H A h v hv hl s L hs _ hb z hz _ j hj
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    have he : A.mulVec v = v := by simpa only [diff_succ,diff_zero,sub_eq_zero] using hl
    have hh : sq w a Q (H z) v ≤ L := h.invariant_transfer hv he hs
      (fun y hy hk => by simpa using hb y hy (hk.trans hK) 0 le_rfl) hz
    simpa [hj'] using hh
  | succ l ih =>
    obtain ⟨C,hC,hc⟩ := ih
    let D := 2*(4*((l:ℝ)+1)^2 + (1+K^2))
    let E := 4+2*K^2
    have hD : 1 ≤ D := by unfold D; nlinarith only [sq_nonneg ((l:ℝ)+1),sq_nonneg K]
    have hE : 1 ≤ E := by unfold E; nlinarith only [sq_nonneg K]
    refine ⟨E*C*D,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE hC) hD,?_⟩
    intro r a w Q H A h v hv hl s L hs hL hb z hz hk j hj
    let u := shorten A (l+1) v
    have hu : star u = u := shorten_real h.real hv _
    have hd : diff (liftShift A) (l+1) u = 0 := shorten_zero hl
    have hh := hc h.tensor hu hd hs (show 0 ≤ D*L by positivity) (by
      intro x hx hk j hj
      have he : 1 ≤ x.im := hx.symm ▸ hs.le
      exact boundary_shorten (h.horizontal _ (zero_lt_one.trans_le he)).1 he hk hj (hb x hx hk)) z hz hk
    have hz' := hs.le.trans hz
    have hp := zero_lt_one.trans_le hz'
    cases j with
    | zero =>
      specialize hh 0 (Nat.zero_le _)
      simp only [diff_zero,Nat.cast_zero,mul_zero,sub_zero] at hh ⊢
      refine (sq_start (A := A) (h.horizontal _ hp).1 hz' hk (Nat.succ_pos l) v).trans ?_
      refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
      rw [Nat.cast_succ,zpow_add_one₀ hp.ne']
      unfold E
      ring
    | succ j =>
      have ht := (sq_left (h.horizontal _ hp).1 hp (diff (liftShift A) j u)).trans (hh j (Nat.le_of_succ_le_succ hj))
      rw [show u = shorten A (l+1) v from rfl,diff_shorten,left_append] at ht
      have ht' : sq w a Q (H z) (diff A (j+1) v) ≤ C*(D*L)*z.im^((↑(l+1):ℤ)-2*(↑(j+1):ℤ)) := by
        refine le_of_mul_le_mul_right (ht.trans_eq ?_) hp
        rw [mul_assoc (C*(D*L)),← zpow_add_one₀ hp.ne']
        congr 2
        omega
      refine ht'.trans ?_
      exact (le_mul_of_one_le_left (by positivity) hE).trans_eq (by ring)

end ZilberPink.Coordinates.WeightEstimate
