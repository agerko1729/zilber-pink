import ZilberPink.ACBCircle
import ZilberPink.ACBMaximum
import Mathlib.Analysis.Complex.AbsMax

/-!
# Comparing sums at the puncture

Approximate the individual boundary values from above
by harmonic functions. An upper bound for the sum on
the punctured disk then bounds the sum of arbitrary
cluster values, chosen separately for each function.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Filter Metric Set
open scoped Topology

private theorem harmonic_bound {b : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ b z)
    {R m : ℝ} (hr : 0 < R) (he : ∀ z : ℂ, ‖z‖ = R → (b z).re ≤ m) : (b 0).re ≤ m := by
  have hf : Differentiable ℂ (Complex.exp ∘ b) := fun z => (analyticAt_cexp.comp (ha z)).differentiableAt
  have ht : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖(Complex.exp ∘ b) z‖ ≤ Real.exp m := by
    intro z hz
    rw [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp]
    exact he z (by simpa using frontier_ball_subset_sphere hz)
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl ht
    (subset_closure (mem_ball_self hr))
  simpa only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp] using hh

private theorem cluster_bound {u : ℂ → ℝ} {R B m : ℝ} (hR : 0 < R)
    (hc : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → ContinuousAt u z ∧ MaximumGerm u z ∧ u z ≤ B)
    {b : ℂ → ℂ} (ha : ∀ z, AnalyticAt ℂ b z) (hm : ∀ z : ℂ, ‖z‖ = R → u z ≤ (b z).re + m)
    {v : ℝ} (hv : MapClusterPt v (𝓝[≠] (0 : ℂ)) u) : v ≤ (b 0).re + m := by
  have ht (z : ℂ) : ContinuousAt (fun y => (b y).re) z := Complex.continuous_re.continuousAt.comp (ha z).continuousAt
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn ⟨_, mem_closedBall_self hR.le⟩
    (fun z _ => (ht z).continuousWithinAt)
  have hh : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z ≤ (b z).re + m := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 hR), self_mem_nhdsWithin] with z hz hn
    rw [add_comm, ← sub_le_iff_le_add]
    refine le_on_puncturedDisk (u := fun t => u t - (b t).re) (B := B - (b x).re) hR ?_ ?_ hn (by simpa using hz)
    · intro t ht' hl
      obtain ⟨h₁,h₂,h₃⟩ := hc t ht' hl
      exact ⟨h₁.sub (ht t), h₂.add_re (ha t).neg, sub_le_sub h₃ (hx (by simpa using hl))⟩
    intro t h
    linarith only [hm t h]
  by_contra! h
  obtain ⟨a,h₁,h₂⟩ := exists_between h
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), (b t).re + m < a :=
    ((ht 0).add continuousAt_const).eventually_lt continuousAt_const h₁
  obtain ⟨z,hl,hz,hb⟩ := ((mapClusterPt_iff_frequently.mp hv _ (Ioi_mem_nhds h₂)).and_eventually
    (hh.and (he.filter_mono nhdsWithin_le_nhds))).exists
  exact hl.not_ge (hz.trans hb.le)

theorem sum_cluster_bound {ι : Type*} (s : Finset ι) (u : ι → ℂ → ℝ)
    (hc : ∀ i, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (u i) z ∧ MaximumGerm (u i) z ∧ u i z ≤ B)
    {v : ι → ℝ} (hv : ∀ i, MapClusterPt (v i) (𝓝[≠] (0 : ℂ)) (u i))
    {m : ℝ} (hm : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∑ i ∈ s, u i z ≤ m) : ∑ i ∈ s, v i ≤ m := by
  classical
  choose B hB using hc
  obtain ⟨R,hR,hU⟩ := puncturedRadius (hm.and ((eventually_all_finset s).mpr fun i _ => hB i))
  have hn (z : ℂ) (hz : ‖z‖ = R) : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hR)
  have ht (ε : ℝ) (hε : 0 < ε) : ∑ i ∈ s, v i ≤ m + 2 * (s.card : ℝ) * ε := by
    have ha (i : ι) : ∃ b : ℂ → ℂ, (∀ z, AnalyticAt ℂ b z) ∧
        ∀ (_ : i ∈ s) z, ‖z‖ = R → |(b z).re - u i z| < ε := by
      by_cases hi : i ∈ s
      · have hh : ContinuousOn (u i) (sphere 0 R) := by
          intro z hz
          have h : ‖z‖ = R := by simpa using hz
          exact ((hU z (hn z h) h.le).2 i hi).1.continuousWithinAt
        obtain ⟨b,hb,hv⟩ := exists_harmonic_approx hh hε
        exact ⟨b,hb,fun _ => hv⟩
      exact ⟨fun _ => 0,fun _ => analyticAt_const,fun h => (hi h).elim⟩
    choose b hb he using ha
    have h₁ : ∑ i ∈ s, v i ≤ ∑ i ∈ s, ((b i 0).re + ε) := by
      refine Finset.sum_le_sum fun i hi => cluster_bound hR (fun z hn hr => (hU z hn hr).2 i hi) (hb i) ?_ (hv i)
      intro z hz
      linarith only [(abs_lt.mp (he i hi z hz)).1]
    have h₂ : (∑ i ∈ s, b i 0).re ≤ m + (s.card : ℝ) * ε := by
      refine harmonic_bound (b := fun z => ∑ i ∈ s, b i z) (fun z => Finset.analyticAt_fun_sum s fun i _ => hb i z) hR ?_
      intro z hz
      have hh : ∑ i ∈ s, (b i z).re ≤ ∑ i ∈ s, (u i z + ε) := by
        refine Finset.sum_le_sum fun i hi => ?_
        linarith only [(abs_lt.mp (he i hi z hz)).2]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hh
      rw [Complex.re_sum]
      exact hh.trans (add_le_add_left (hU z (hn z hz) hz.le).1 _)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h₁
    rw [Complex.re_sum] at h₂
    linarith only [h₁,h₂]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hp : 0 < 2 * (s.card : ℝ) + 1 := by positivity
  have hh := ht (ε / (2 * (s.card : ℝ) + 1)) (div_pos hε hp)
  have he := mul_div_cancel₀ ε hp.ne'
  linarith only [hh,he,div_pos hε hp]

end ZilberPink.Coordinates.PuncturedLine
