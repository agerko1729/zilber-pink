import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Covering sublevel sets of holomorphic functions by small disks

When a value on the inner disk is small, form a divided difference
based there. Its upper bound on the unit disk increases by a factor
of four. Its lower bound at the distinguished point increases by
a factor of eight. Iteration bounds the number of disks needed.
-/

namespace ZilberPink.Separation

open Set Metric
open scoped Topology

private theorem difference_norm (f : ℂ → ℂ) (z w : ℂ) :
    ‖w - z‖ * ‖dslope f z w‖ = ‖f w - f z‖ := by
  rw [← norm_smul, sub_smul_dslope]

private theorem difference_upper {f : ℂ → ℂ} {U : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hu : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ U)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 32) :
    DifferentiableOn ℂ (dslope f z) (closedBall 0 1) ∧
      ∀ w, ‖w‖ ≤ 1 → ‖dslope f z w‖ ≤ 4 * U := by
  have h₀ : closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith))) ball_subset_closedBall
  have hd := (Complex.differentiableOn_dslope h₀).mpr hf
  refine ⟨hd, fun w hw => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball subset_rfl) ?_ ?_⟩
  · intro t ht
    have ht' : ‖t‖ = 1 := by simpa using frontier_ball_subset_sphere ht
    have htz : 1 / 2 ≤ ‖t - z‖ := by linarith [norm_sub_norm_le t z]
    have h := mul_le_mul_of_nonneg_right htz (norm_nonneg (dslope f z t))
    rw [difference_norm] at h
    linarith [norm_sub_le (f t) (f z), hu t ht'.le, hu z (by linarith)]
  · rw [closure_ball _ (by norm_num)]
    exact mem_closedBall_zero_iff.mpr hw

theorem sublevel_disks (n : ℕ) {f : ℂ → ℂ} {U L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hu : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ U)
    {x : ℂ} (hx : ‖x‖ ≤ 1 / 32) (hl : L ≤ ‖f x‖) (h : U < 2^n * L) :
    ∃ Z : Finset ℂ, Z.card ≤ n ∧ ∀ y, ‖y‖ ≤ 1 / 32 → (∀ z ∈ Z, δ ≤ dist y z) →
      δ ^ n * L / 2 ≤ ‖f y‖ := by
  classical
  induction n generalizing f U L with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact (h.not_ge (hl.trans (hu x (by linarith)))).elim
  | succ n ih =>
    by_cases he : ∃ z, ‖z‖ ≤ 1 / 32 ∧ ‖f z‖ < δ ^ (n+1) * L / 2
    swap
    · exact ⟨∅, by simp, fun y hy _ => le_of_not_gt fun hh => he ⟨y,hy,hh⟩⟩
    obtain ⟨z,hz,hs⟩ := he
    have hsmall : ‖f z‖ ≤ L / 2 := by
      have he := mul_le_mul_of_nonneg_right (pow_le_one₀ hδ.le hδ' (n := n+1)) hL.le
      linarith
    obtain ⟨hg,hU⟩ := difference_upper hf hu hz
    have hgx : 8 * L ≤ ‖dslope f z x‖ := by
      have hh : ‖x - z‖ ≤ 1 / 16 := by linarith [norm_sub_le x z]
      have hr := mul_le_mul_of_nonneg_right hh (norm_nonneg (dslope f z x))
      rw [difference_norm] at hr
      linarith [norm_sub_norm_le (f x) (f z)]
    have hr : 4 * U < 2 ^ n * (8 * L) := by
      rw [pow_succ] at h
      linarith
    obtain ⟨Z,hZ,he⟩ := ih (by positivity) hg hU hgx hr
    refine ⟨insert z Z, (Finset.card_insert_le _ _).trans (by omega), fun y hy hnear => ?_⟩
    have hj := he y hy fun t ht => hnear t (Finset.mem_insert_of_mem ht)
    have hdist := hnear z (Finset.mem_insert_self ..)
    rw [dist_eq_norm] at hdist
    have hl' := mul_le_mul hdist hj (by positivity) (norm_nonneg (y-z))
    rw [difference_norm] at hl'
    rw [pow_succ] at hs ⊢
    nlinarith only [hl',hs,norm_sub_le (f y) (f z),norm_nonneg (f z)]

end ZilberPink.Separation
