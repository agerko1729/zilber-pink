import ZilberPink.DirichletWeightedControl
import ZilberPink.DirichletWeightedCycles

/-!
# Comparison by finite mesh steps on a compact parameter set

The upper bound for the integrated trials is independent of the
accuracy of the initial trial. The size of the mesh can depend
arbitrarily on that accuracy.
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section

def ApproxSteps (K : Set ℂ) (e : ℂ → ℝ) (c : ℂ) : Prop :=
  ∃ M : ℝ, ∀ ε > (0:ℝ), ∃ s ∈ Ioc 0 ε, ∃ G : ℕ → ℂ → ℝ,
    (∀ j, Continuous (G j) ∧ ∀ x ∈ K, e x ≤ G j x) ∧
    (∫ x in K, G 0 x - e x) ≤ ε ∧
    ∀ j : ℕ, (j:ℝ) * (s^2/4) ≤ 1 →
      (∫ x in K, G j x) ≤ M ∧ ∀ x ∈ K, G (j+1) x ≤ step c (G j) (s,x) + s^2/4 * ε

variable {K : Set ℂ} {f q e : ℂ → ℝ} {r : ℝ} {c : ℂ}

theorem ApproxSteps.test (h : ApproxSteps K e c) (hk : IsCompact K) (he : ContinuousOn e K)
    (he0 : ∀ x ∈ K, 0 ≤ e x) (hr : 0 < r)
    (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (htf : cthickening r (tsupport f) ⊆ K)
    (hq : ContDiff ℝ ∞ q) (hcq : HasCompactSupport q) (hm : ∀ x, 0 ≤ q x)
    (htq : cthickening r (tsupport q) ⊆ K) (hqf : ∀ x ∈ K, operator (-c) f x ≤ q x) :
    0 ≤ moment K (operator (-c) f) e := by
  by_contra! hneg
  obtain ⟨M,hM⟩ := h
  obtain ⟨A,B,hA,hB,hstep⟩ := deficit_step (M := M) hk he he0 hf hcf hn htf hq hcq hm htq hqf hneg
  obtain ⟨C,hC,hbound⟩ := deficit_bound hk hf.continuous.continuousOn hq.continuous.continuousOn he hA.le
  have hs (a : ℝ) : ∀ᶠ ε in 𝓝 (0:ℝ), a*ε < 1 :=
    ((continuous_const.mul continuous_id).continuousAt : ContinuousAt (fun ε : ℝ => a*ε) 0).eventually
      (gt_mem_nhds (by simp))
  have hv : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < r ∧ ε < 1 ∧ C*ε < 1 ∧ (A*C)*ε < 1 ∧ B*ε < 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hr),
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),nhdsWithin_le_nhds (hs C),
      nhdsWithin_le_nhds (hs (A*C)),nhdsWithin_le_nhds (hs B)] with ε h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨ε,hε,hεr,hε1,hεC,hεA,hεB⟩ := hv.exists
  obtain ⟨s,⟨hs,hse⟩,G,hG,hG0,hg⟩ := hM ε hε
  let a := fun j => deficit K f q e A (G j)
  have h0 : a 0 ≤ C*ε := (hbound _ (hG 0).1.continuousOn (hG 0).2).trans (mul_le_mul_of_nonneg_left hG0 hC)
  have h1 : A*a 0 ≤ 1 := (mul_le_mul_of_nonneg_left h0 hA.le).trans (by rw [← mul_assoc]; exact hεA.le)
  apply no_deficit (g := a) (δ := s^2/4) (by positivity) zero_lt_one hA.le (h0.trans_lt hεC) h1
    (fun j _ => deficit_nonneg hk hn hm hA.le (hG (j+1)).2)
  intro j hj
  obtain ⟨hgm,hgs⟩ := hg j hj
  have ht := hstep s ε hs.le (hse.trans hε1.le) (hse.trans hεr.le) hse (G j) (G (j+1))
    (hG j).1 (hG (j+1)).1 (hG j).2 hgm hgs
  change a (j+1) ≤ a j + s^2/4*(A*a j-3+B*ε) at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hεB.le (show 0 ≤ s^2/4 by positivity)]

end
end ZilberPink.Energy.Dirichlet.Weighted
