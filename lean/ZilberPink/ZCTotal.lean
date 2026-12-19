import ZilberPink.ZCScale

/-!
# Uniform bound on the normalized quadratic form of the tangent
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Set Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A : Mat r} (P : Peripheral A)

theorem term_sum_bound (B R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v u a b : ℝ) (T : ℕ → Mat r), v ∈ Icc 0 1 → u ∈ Icc 0 1 →
      |a| ≤ B → |b| ≤ B → (∀ k ≤ P.n, ‖T k‖ ≤ R) →
      frobeniusSq (∑ k ∈ Finset.range P.n, P.term k v u a b (T k) (T (k+1))) ≤ C := by
  let K := {T : ℕ → Mat r | ∀ k, T k ∈ closedBall 0 R}
  let U := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-B) B ×ˢ Icc (-B) B ×ˢ K
  have hc : IsCompact K := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hu : IsCompact U := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod hc)))
  let f := fun x : ℝ × ℝ × ℝ × ℝ × (ℕ → Mat r) =>
    frobeniusSq (∑ k ∈ Finset.range P.n, P.term k x.1 x.2.1 x.2.2.1 x.2.2.2.1
      (x.2.2.2.2 k) (x.2.2.2.2 (k+1)))
  have hf : Continuous f := by
    unfold f term increment angular frobeniusSq
    simp only [pull_apply]
    fun_prop
  obtain ⟨c, hh⟩ := (hu.image hf).bddAbove
  refine ⟨max 1 c, zero_lt_one.trans_le (le_max_left ..), fun v u a b T hv hu' ha hb hT => ?_⟩
  let S := fun k => T (min k P.n)
  have hm : (v, u, a, b, S) ∈ U :=
    ⟨hv, hu', abs_le.mp ha, abs_le.mp hb, fun k => mem_closedBall_zero_iff.mpr (hT _ (min_le_right ..))⟩
  have he : frobeniusSq (∑ k ∈ Finset.range P.n, P.term k v u a b (T k) (T (k+1))) = f (v,u,a,b,S) := by
    unfold f
    apply congrArg frobeniusSq
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    simp only [S, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h)]
  exact he.le.trans ((hh (mem_image_of_mem f hm)).trans (le_max_right ..))

end ZilberPink.Energy.Hermitian.Peripheral
