import ZilberPink.YDPlanar
import ZilberPink.YDCutoffEstimate

/-!
# The measured subarc and upper cutoff in one planar domain

The differential bound and the area estimates are in the
metric with conformal density ρ. All Poincaré estimates
use Euclidean area.
-/

namespace ZilberPink.Energy.PathDisks

open Set Filter MeasureTheory Function

variable {U B : Set ℂ} {e ρ ψ : ℂ → ℝ} {μ : Measure ℂ} {s t u v E : ℝ}

theorem planar_subarc (P : PathDisks s t)
    (hU : IsOpen U) (he : LocallyLipschitzOn U e) (hm : Measurable e)
    (hp : ∀ x ∈ U, 0 < e x) (h : Weak.Laplacian U (Weak.reciprocal ∘ e) μ)
    (hψ : LocallyLipschitzOn U ψ) (hψ' : ∀ x ∈ U, ψ x ∈ Icc 0 1)
    (hB : IsCompact B) (hsub : B ⊆ U)
    (hmρ : Measurable ρ) (hc : ContinuousOn ρ B) (hpρ : ∀ x ∈ B, 0 < ρ x)
    (hd : ∀ᵐ x ∂volume.restrict B, ‖fderiv ℝ (Real.log ∘ e) x‖ ≤ ρ x)
    {A D T C V L N : ℝ} (hA : 8 * E ≤ A) (hL : ∀ x, |deriv (Cutoff.energy A) x| ≤ L)
    (hq : tsupport (Cutoff.test A ψ e) ⊆ B)
    (harea : (∫ x in B, (ρ x)^2) ≤ V * D)
    (hbase : (∫ x in B, ρ x * ‖fderiv ℝ ψ x‖) ≤ C * D / T)
    (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) (hD : ∀ a ∈ Icc u v, (P.D a).region ⊆ U)
    (hreg : ∀ a ∈ Icc u v, ∃ K : NNReal, LipschitzOnWith K (Real.log ∘ e) (P.D a).region ∧
      (K:ℝ) * (P.D a).radius ≤ Real.log 2 / 8)
    (hone : ∀ a ∈ Icc u v, ∀ x ∈ (P.D a).region, ψ x = 1)
    (h₀ : e (P.D u).center = E) (h₁ : e (P.D v).center = 2*E)
    (hb : ∀ a ∈ Icc u v, e (P.D a).center ∈ Icc E (2*E))
    (hn : 3 * P.cost t + 2 ≤ N) :
    ∃ w : MeasuredChain ℂ E 16 8, (w.last + 1 : ℕ) ≤ N ∧
      Nonempty (CutoffEstimate ℂ D T A C V L (∫ y, w.test y ∂w.lap)) := by
  have hE : 0 < E := h₀ ▸ hp _ (hD _ (left_mem_Icc.mpr hu) (Metric.mem_closedBall_self (P.D u).pos.le))
  have hq' := (Cutoff.local_test hψ he hp A).continuousOn
  obtain ⟨w,hw,hwq,_,hwl⟩ := P.planar_chain hU he hm hp h hq' (hq.trans hsub)
    (hB.of_isClosed_subset (isClosed_tsupport _) hq) (fun x hx => Cutoff.test_nonneg (hψ' x hx).1)
    hs hu ht hD hreg (fun a ha x hx hx' => Cutoff.test_one (hone a ha x hx)
      (hp x (hD a ha hx)) (by linarith)) h₀ h₁ hb
  refine ⟨w,by simpa only [Nat.cast_add,Nat.cast_one] using hw.trans hn,?_⟩
  rw [hwq,hwl]
  exact Cutoff.estimate hU he hm hp (Weak.potential_laplacian hU hm he hp h) hψ
    (fun x hx => hψ' x (hsub hx)) hB hsub hmρ hc hpρ hd (by linarith) hL hq harea hbase

end ZilberPink.Energy.PathDisks
