import ZilberPink.StringGrowthBoundary
import ZilberPink.StringGrowthTransfer

/-! # Uniform propagation for a fixed nilpotent logarithm and vector -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix DiskMetric Set NormedSpace

variable {r : ℕ} {N : Mat r} {l j : ℕ} {v : Vec r}

theorem log_transfer (hn : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N) (hv : star v = v)
    (hl : (N^(l+1)).mulVec v = 0) (hj : j ≤ l) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
      {H : ℂ → Mat r}, Shift w a Q H (exp N) → ∀ {s L : ℝ}, 1 < s → 0 ≤ L →
      (∀ z : ℂ, z.im = s → |z.re| ≤ K → ∀ i ≤ l, sq w a Q (H z) ((N^i).mulVec v) ≤ L*s^((l:ℤ)-2*i)) →
      ∀ z : ℂ, s ≤ z.im → |z.re| ≤ K → sq w a Q (H z) ((N^j).mulVec v) ≤ C*L*z.im^((l:ℤ)-2*j) := by
  obtain ⟨u,hu,hd,he,hh⟩ := Growth.represents (j := j) hn hr hv hl
  choose b hb hg using hh
  choose A hA hc using fun i : Fin (l+1) => Growth.cycle_bound hl i.val (hb i.val)
  obtain ⟨M,hM⟩ := (finite_range A).bddAbove
  obtain ⟨C,hC,ht⟩ := string_transfer K hK l
  let D := max M 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right ..)
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C*D,mul_pos hC' hD,?_⟩
  intro a w Q H h s L hs hL hp z hz hk
  have hf (x : ℂ) (hx : x.im = s) (hk : |x.re| ≤ K) (i : ℕ) (hi : i ≤ l) :
      sq w a Q (H x) (diff (exp N) i u) ≤ D*L*x.im^((l:ℤ)-2*i) := by
    let t : Fin (l+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    have hB := (h.horizontal x (hx.symm ▸ zero_lt_one.trans hs)).1
    rw [hg,hx]
    exact (hc t hB hs.le hL (hp x hx hk)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hM (mem_range_self t)).trans (le_max_left ..)) hL) (by positivity))
  rw [← he,mul_assoc C D L]
  exact ht h hu hd hs (mul_nonneg hD.le hL) hf z hz hk j hj

end ZilberPink.Coordinates.WeightEstimate
