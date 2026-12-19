import ZilberPink.LocalBranchTaylor

/-! # Isolation of zeros at centers of least multiplicity -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Coordinates.Weierstrass Filter Metric
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : E} {m : ℕ} {f : E × ℂ → ℂ}

theorem no_zeros (hf : AnalyticAt ℂ f (x,0)) (hm : analyticOrderAt (fun z : ℂ => f (x,z)) 0 = (m:ℕ∞)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, (m:ℕ∞) ≤ analyticOrderAt (fun z : ℂ => f (y,z)) 0 →
      ∀ z ∈ closedBall (0:ℂ) r, z ≠ 0 → f (y,z) ≠ 0 := by
  obtain ⟨R,U,_,hU,he,ht⟩ := taylor_test hf m
  have hs : AnalyticAt ℂ (fun z : ℂ => (x,z)) 0 := analyticAt_const.prod analyticAt_id
  obtain ⟨g,hg,hg₀,hg'⟩ := (hf.comp hs).analyticOrderAt_eq_natCast.mp hm
  have hu : U (x,0) ≠ 0 := by
    have hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), U (x,z) = g z := by
      filter_upwards [(hs.continuousAt.eventually he).filter_mono nhdsWithin_le_nhds,
        hg'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz' hne
      rw [(ht.self_of_nhds).mp hm.ge,lower_zero,zero_add] at hz
      simp only [Function.comp_apply,sub_zero,smul_eq_mul] at hz'
      exact mul_left_cancel₀ (pow_ne_zero _ hne) (hz.symm.trans hz')
    have hh := tendsto_nhds_unique_of_eventuallyEq ((hU.comp hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hd
    exact hh.trans_ne hg₀
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (he.and (hU.continuousAt.eventually_ne hu))
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [ht,ball_mem_nhds x hε] with y hy hy' hm z hz hn
  obtain ⟨he,hne⟩ := hh (show (y,z) ∈ ball (x,0) ε from max_lt hy' (lt_of_le_of_lt hz (half_lt_self hε)))
  rw [he,hy.mp hm,lower_zero,zero_add]
  exact mul_ne_zero (pow_ne_zero _ hn) hne

end ZilberPink.ComplexGerms.LocalBranch
