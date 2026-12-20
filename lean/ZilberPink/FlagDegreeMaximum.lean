import ZilberPink.LogDegreeInfinity
import ZilberPink.ACHWeightedTest

/-!
# A maximum principle on the affine line with decay at infinity
-/

namespace ZilberPink.Coordinates.FlagDegree

open Filter Set Fuchsian WeightedDisk
open scoped Topology
noncomputable section

variable {f : ℂ → ℝ}

theorem global_max (hc : Continuous f) (hi : Tendsto (fun t : ℂ => f t⁻¹) (𝓝[≠] 0) (𝓝 0))
    (hm : ∀ x, 0 < f x → IsLocalMax f x → ∀ᶠ y in 𝓝 x, f y = f x) : ∀ x, f x ≤ 0 := by
  have hn : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Metric.cobounded_eq_cocompact (α := ℂ) ▸ tendsto_inv₀_cobounded,?_⟩
    filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with t ht
    exact inv_ne_zero ht
  have ht : Tendsto f (cocompact ℂ) (𝓝 0) := by
    simpa only [Function.comp_def,inv_inv] using hi.comp hn
  intro x
  by_contra! hp
  obtain ⟨K,hk,hK⟩ := mem_cocompact.mp (ht.eventually (gt_mem_nhds hp))
  have hx : x ∈ K := not_not.mp fun hh => lt_irrefl (f x) (hK hh)
  obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
  have hh (y) : f y ≤ f z := by
    by_cases hy : y ∈ K
    · exact hmax hy
    exact (show f y < f x from hK hy).le.trans (hmax hx)
  have ho : IsOpen {y | f y = f z} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    change f y = f z at hy
    have hl : IsLocalMax f y := Eventually.of_forall fun t => (hh t).trans_eq hy.symm
    exact (hm y (hp.trans_le ((hh x).trans_eq hy.symm)) hl).mono fun t ht => ht.trans hy
  have he := IsClopen.eq_univ ⟨isClosed_eq hc continuous_const,ho⟩ ⟨z,rfl⟩
  obtain ⟨t,ht⟩ := (hi.eventually (gt_mem_nhds hp)).exists
  exact ht.not_ge ((hh x).trans_eq (show f t⁻¹ = f z from he.ge (mem_univ _)).symm)

theorem test_decay {g : ℂ → ℝ} {B : ℂ → ℂ} {z : ℂ} {N : ℕ} (hb : ContinuousAt B z)
    (hg : ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] z, ‖t-z‖^N * g t ≤ C)
    (he : ∀ᶠ t in 𝓝[≠] z, 0 ≤ f t ∧ f t = ‖t-z‖^(N+1) * g t * ‖B t‖) :
    Tendsto f (𝓝[≠] z) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hg
  have hh : Tendsto (fun t => ‖t-z‖ * C * ‖B t‖) (𝓝[≠] z) (𝓝 0) := by
    have hc : ContinuousAt (fun t => ‖t-z‖ * C * ‖B t‖) z :=
      ((continuousAt_id.sub continuousAt_const).norm.mul continuousAt_const).mul hb.norm
    simpa only [sub_self,norm_zero,zero_mul] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
  refine squeeze_zero' (he.mono fun _ h => h.1) ?_ hh
  filter_upwards [he,hC] with t ht hc
  rw [ht.2,pow_succ',mul_assoc ‖t-z‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (norm_nonneg _)

def capped (P : Finset ℂ) (N : ℕ) (q : ℂ → ℝ) (z : ℂ) : ℝ := ‖poles P z‖^(N+1) * q z

theorem capped_zero {P : Finset ℂ} {N : ℕ} {q : ℂ → ℝ} {z : ℂ} (hz : z ∈ P) : capped P N q z = 0 := by
  have hn : poles P z = 0 := not_ne_iff.mp fun h => (poles_ne_zero _ _).mp h hz
  simp [capped,hn]

theorem mul_max {B : ℂ → ℂ} {z : ℂ} {g : ℂ → ℝ} (hq : Test g z) (hb : AnalyticAt ℂ B z)
    (he : ∀ᶠ t in 𝓝 z, f t = g t * ‖B t‖) :
    ContinuousAt f z ∧ (IsLocalMax f z → ∀ᶠ t in 𝓝 z, f t = f z) := by
  refine ⟨(hq.continuous.mul hb.continuousAt.norm).congr_of_eventuallyEq he,fun hm => ?_⟩
  have hg : IsLocalMax (fun t => g t * ‖B t‖) z :=
    (hm.and he).mono fun _ ht => ht.2.symm.trans_le (ht.1.trans_eq he.self_of_nhds)
  exact (he.and (hq.max B hb hg)).mono fun t ht => ht.1.trans (ht.2.trans he.self_of_nhds.symm)

end
end ZilberPink.Coordinates.FlagDegree
