import ZilberPink.MovingTestStability

/-!
# Projected ranks for a varying logarithm with fixed weights

This is the semicontinuity argument of `MovingTestStability`.
We use only the dimension equalities on the nonpositive weights,
allowing several different logarithms and changes of splitting.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Module Filter SplitLimit Set
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

variable {r : ℕ} {N L : Mat r} (D : Chains N) {w : ℤ} {a : Fin r → ℤ}

structure BalancedSteps (w : ℤ) (a : Fin r → ℤ) (L : Mat r) : Prop where
  det : L.det ≠ 0
  negative_sum {k : ℤ} (hk : k ≤ 0) (p : ℤ) :
    D.stepDim a L p k + D.stepDim a L (w+k+1-p) k =
      D.jump ⊤ k + D.stepDim a L p (k-1) + D.stepDim a L (w+k+1-p) (k-1)

theorem LimitFiltration.balancedSteps (h : D.LimitFiltration w a L) : D.BalancedSteps w a L :=
  ⟨h.det,fun hk p => h.negative_sum D hk p⟩

theorem BalancedSteps.stepDim_eq (h : D.BalancedSteps w a L) {k : ℤ} (hk : k ≤ 0) (p : ℤ) :
    ∀ᶠ T in 𝓝 L, D.BalancedSteps w a T → D.stepDim a T p k = D.stepDim a L p k := by
  obtain ⟨d,hd⟩ := D.exists_bottom
  let b := -(d:ℤ)-1
  have aux (n : ℕ) : ∀ k : ℤ, k ≤ b+n → k ≤ 0 → ∀ p : ℤ,
      ∀ᶠ T in 𝓝 L, D.BalancedSteps w a T → D.stepDim a T p k = D.stepDim a L p k := by
    induction n with
    | zero =>
      intro k hb _ p
      have he : D.level k = ⊥ := by
        apply bot_unique
        rw [← hd]
        apply D.level_mono
        unfold b at hb
        omega
      exact Eventually.of_forall fun T _ => by unfold stepDim; rw [he,inf_bot_eq,inf_bot_eq]
    | succ n ih =>
      intro k hn hk p
      let q := w+k+1-p
      have ht := ih (k-1) (by omega) (by omega)
      filter_upwards [ht p,ht q,D.stepDim_upper a h.det p k,D.stepDim_upper a h.det q k] with T hp hq hp' hq' hT
      have he := hT.negative_sum hk p
      have hh := h.negative_sum hk p
      unfold q at hq hq'
      rw [hp hT,hq hT,← hh] at he
      omega
  exact aux (d+1) k (by unfold b;omega) hk p

theorem BalancedSteps.rank_eq (h : D.BalancedSteps w a L) {k : ℤ} (hk : k ≤ 0) (p : ℤ) :
    ∀ᶠ T in 𝓝 L, D.BalancedSteps w a T →
      Filtered.rank (D.level k) (stepSpace a T p) = Filtered.rank (D.level k) (stepSpace a L p) := by
  filter_upwards [h.stepDim_eq D hk p] with T he hT
  unfold Filtered.rank
  rw [finrank_step_eq a p hT.det h.det]
  exact congrArg (fun n : ℤ => (finrank ℂ (stepSpace a L p) : ℤ)-n) (he hT)

end
end ZilberPink.Coordinates.WeightEstimate.Chains
