import ZilberPink.StringGrowthCycle

/-! # Uniform boundary controls for vectors in a nilpotent string -/

namespace ZilberPink.Coordinates.WeightEstimate.Growth

open Matrix DiskMetric Set

variable {r : ℕ} {N : Mat r} {l : ℕ} {v b : Vec r}

theorem cycle_bound (hl : (N^(l+1)).mulVec v = 0) (i : ℕ) (hb : b ∈ cycle N v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r},
      Polarized w a Q B → ∀ {s L : ℝ}, 1 ≤ s → 0 ≤ L →
      (∀ j ≤ l, sq w a Q B ((N^j).mulVec v) ≤ L * s^((l:ℤ)-2*j)) →
      sq w a Q B ((N^i).mulVec b) ≤ C * L * s^((l:ℤ)-2*i) := by
  unfold cycle at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨j,rfl⟩ := hb
    refine ⟨1,zero_le_one,?_⟩
    intro a w Q B hB s L hs hL hh
    rw [mulVec_mulVec,← pow_add,one_mul]
    by_cases h : i+j ≤ l
    · exact (hh (i+j) h).trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hs (by omega)) hL)
    obtain ⟨n,hn⟩ : ∃ n, i+j = n+(l+1) := ⟨i+j-(l+1),by omega⟩
    rw [hn,pow_add,← mulVec_mulVec,hl,mulVec_zero]
    simp only [DiskMetric.sq,MetricCompact.quadratic,mulVec_zero,dotProduct_zero,Complex.zero_re]
    positivity
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intros
    simp [DiskMetric.sq,MetricCompact.quadratic]
  | add u b _ _ hu hb =>
    obtain ⟨C,hC,hc⟩ := hu
    obtain ⟨D,hD,hd⟩ := hb
    refine ⟨2*(C+D),by positivity,?_⟩
    intro a w Q B hB s L hs hL hh
    rw [mulVec_add]
    exact (sq_sum hB _ _).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hc hB hs hL hh) (hd hB hs hL hh)) (by norm_num)).trans_eq (by ring))
  | smul y u _ hu =>
    obtain ⟨C,hC,hc⟩ := hu
    refine ⟨‖y‖^2*C,by positivity,?_⟩
    intro a w Q B hB s L hs hL hh
    rw [mulVec_smul,sq_smul]
    exact (mul_le_mul_of_nonneg_left (hc hB hs hL hh) (by positivity)).trans_eq (by ring)

end ZilberPink.Coordinates.WeightEstimate.Growth
