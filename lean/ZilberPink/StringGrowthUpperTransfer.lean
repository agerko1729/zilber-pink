import ZilberPink.StringGrowthChains
import ZilberPink.StringGrowthLog

/-! # Propagating a chain norm estimate uniformly from a horizontal line -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open DiskMetric Matrix Set Module NormedSpace

variable {r : ℕ} {M N : Mat r} (D : Chains N) (E : Chains M)

theorem upper_transfer (hn : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N)
    (he : ∀ j, D.level j ≤ E.level j) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
      {H : ℂ → Mat r}, Shift w a Q H (exp N) → ∀ {s L : ℝ}, 1 < s → 0 ≤ L →
      (∀ z : ℂ, z.im = s → |z.re| ≤ K → E.Upper w a Q (H z) s L) →
      ∀ z : ℂ, s ≤ z.im → |z.re| ≤ K → D.Upper w a Q (H z) z.im (C*L) := by
  obtain ⟨c,hc,hh⟩ := D.column_comparison E he
  choose A hA ha using fun i : D.Index =>
    log_transfer hn hr (D.real_v i.1) (D.nil i.1) (Nat.le_of_lt_succ i.2.isLt) K hK
  obtain ⟨T,hT⟩ := (finite_range A).bddAbove
  let B := max T 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨2^(Fintype.card D.Index)*(B*c),by positivity,?_⟩
  intro a w Q H h s L hs hL hp z hz hk
  have hz' := (zero_lt_one.trans hs).trans_le hz
  rw [mul_assoc]
  apply D.upper_columns (h.horizontal _ hz').1
  intro i
  have hf (x : ℂ) (hx : x.im = s) (hk : |x.re| ≤ K) (j : ℕ) (hj : j ≤ D.l i.1) :
      sq w a Q (H x) ((N^j).mulVec (D.v i.1)) ≤ c*L*s^((D.l i.1:ℤ)-2*j) := by
    let t : D.Index := ⟨i.1,⟨j,Nat.lt_succ_of_le hj⟩⟩
    have he := ((hp x hx hk _ (D.real_basis hr t)).trans (mul_le_mul_of_nonneg_left (hh s hs.le t) hL))
    rw [D.basis_eq] at he
    exact he.trans_eq (by unfold grade t; dsimp; ring)
  have ht : A i ≤ B := (hT (mem_range_self i)).trans (le_max_left ..)
  rw [D.basis_eq]
  refine (ha i h hs (mul_nonneg hc.le hL) hf z hz hk).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hc.le) hL) (by positivity)

end ZilberPink.Coordinates.WeightEstimate.Chains
