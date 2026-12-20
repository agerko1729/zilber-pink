import ZilberPink.FlagDegreeMaximum
import ZilberPink.LogDegreeOrder

/-!
# Weighted tests for a polynomial tuple without base points
-/

namespace ZilberPink.Coordinates.FlagDegree

open Filter Fuchsian WeightedDisk
open scoped Topology
noncomputable section

variable {I : Type} {P : Finset ℂ} {N : ℕ} {v : I → Polynomial ℂ} {q : ℂ → ℝ}

def value (g : Polynomial ℂ) (q : ℂ → ℝ) (t : ℂ) : ℝ := ‖g.eval t‖^2 * q t

structure Tests (P : Finset ℂ) (N : ℕ) (v : I → Polynomial ℂ) (q : ℂ → ℝ) : Prop where
  positive : ∀ z ∉ P, 0 < q z
  free : ∀ z, ∃ i, (v i).eval z ≠ 0
  ordinary : ∀ z ∉ P, ∀ i, Test (value (v i) q) z
  finite : ∀ z ∈ P, ∀ i, ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] z, ‖t-z‖^N * value (v i) q t ≤ C
  infinity : ∀ i, ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖t‖^N * value (v i) q t⁻¹ ≤ C

variable (h : Tests P N v q) {z : ℂ}

include h in
theorem Tests.pos (hz : z ∉ P) : 0 < capped P N q z :=
  mul_pos (pow_pos (norm_pos_iff.mpr ((poles_ne_zero _ _).mpr hz)) _) (h.positive z hz)

include h in
theorem Tests.regular (hz : z ∉ P) : ContinuousAt (capped P N q) z ∧
    (IsLocalMax (capped P N q) z → ∀ᶠ t in 𝓝 z, capped P N q t = capped P N q z) := by
  obtain ⟨i,hi⟩ := h.free z
  have ha : AnalyticAt ℂ (v i).eval z := analyticAt_id.aeval_polynomial _
  have hb : AnalyticAt ℂ (fun t => poles P t^(N+1) / (v i).eval t ^2) z :=
    ((analyticAt_poles _ _).pow _).div (ha.pow 2) (pow_ne_zero _ hi)
  refine mul_max (h.ordinary z hz i) hb ?_
  filter_upwards [ha.continuousAt.eventually_ne hi] with t ht
  simp only [value,capped,norm_div,norm_pow]
  field_simp [norm_ne_zero_iff.mpr ht]

include h in
theorem Tests.puncture (hz : z ∈ P) : ContinuousAt (capped P N q) z := by
  obtain ⟨i,hi⟩ := h.free z
  have ha : AnalyticAt ℂ (v i).eval z := analyticAt_id.aeval_polynomial _
  have hb : AnalyticAt ℂ (fun t => poles (P.erase z) t^(N+1) / (v i).eval t ^2) z :=
    ((analyticAt_poles _ _).pow _).div (ha.pow 2) (pow_ne_zero _ hi)
  have hh : Tendsto (capped P N q) (𝓝[≠] z) (𝓝 0) := by
    refine test_decay hb.continuousAt (h.finite z hz i) ?_
    filter_upwards [eventually_off P z,(ha.continuousAt.eventually_ne hi).filter_mono nhdsWithin_le_nhds]
      with t ht hn
    refine ⟨(h.pos ht).le,?_⟩
    have he : poles (P.erase z) t * (t-z) = poles P t := Finset.prod_erase_mul _ _ hz
    simp only [capped,value,← he,norm_mul,mul_pow,norm_div,norm_pow]
    field_simp [norm_ne_zero_iff.mpr hn]
  intro s hs
  rw [capped_zero hz] at hs
  change ∀ᶠ t in 𝓝 z, capped P N q t ∈ s
  filter_upwards [eventually_nhdsWithin_iff.mp (hh.eventually hs)] with t ht
  by_cases hn : t = z
  · rw [hn,capped_zero hz]; exact mem_of_mem_nhds hs
  exact ht hn

include h in
theorem Tests.nondecay : ¬ Tendsto (fun t : ℂ => capped P N q t⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  intro hh
  have hc : Continuous (capped P N q) := continuous_iff_continuousAt.mpr fun z => by
    by_cases hz : z ∈ P
    · exact h.puncture hz
    exact (h.regular hz).1
  have hu := global_max hc hh fun z hz => (h.regular (fun hn => hz.ne' (capped_zero hn))).2
  obtain ⟨t,ht⟩ := (eventually_off P 0).exists
  exact (h.pos ht).not_ge (hu t)

end
end ZilberPink.Coordinates.FlagDegree
