import ZilberPink.PeriodMaximum
import ZilberPink.ProjectiveDimension

/-!
# Period dimension on a possibly singular base

A successful period test has full flag rank. Arbitrarily near the
center its base chart is an immersion. The algebraic height bound
for immersed germs therefore applies without smoothness assumptions.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {f : Vec d → X} {j : Fin n} {a : Fin r → ℤ} {H : X → Mat r} {B : Vec d → Mat r}

/-- The chart of the base plot may ramify at the center. Full flag
rank still forces it to be immersed arbitrarily close to the center. -/
theorem frequently_immersed_of_flagKernel
    (hj : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (f t) j ≠ 0) (hf : AnalyticAt ℂ (M.chart j ∘ f) 0)
    (hb : HorizontalFrame a (H ∘ f) B) (hk : flagKernel a B ⊆ {0}) :
    ∃ᶠ t in 𝓝 (0 : Vec d), Function.Injective (fderiv ℂ (M.chart j ∘ f) t) := by
  have hr := frequently_flagRank_le_chart_rank (H := H) hj hf hb.analytic hb.flags
  rw [flagRank_eq_dim hb.flags.self_of_nhds.1 hk] at hr
  refine hr.mono fun t ht => ?_
  let L := (fderiv ℂ (M.chart j ∘ f) t).toLinearMap
  change Function.Injective L
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have hd := L.finrank_range_add_finrank_ker
  change d ≤ finrank ℂ L.range at ht
  have hs : finrank ℂ (Vec d) = d := by simp [Vec]
  rw [hs] at hd
  omega

namespace Variation

variable [IrreducibleSpace X] (V : Variation M r)

theorem periodTest_le_sdim (Z : Subvariety X) (h : V.periodTest (Z : Set X) d) :
    (d : ℤ) ≤ sdim Z := by
  obtain ⟨i, f, B, ⟨j, hj, hf⟩, hz, hb, hk⟩ := h
  have hi := frequently_immersed_of_flagKernel hj hf hb hk
  obtain ⟨t, hit, hft, hjt, hzt⟩ := (hi.and_eventually
    (hf.eventually_analyticAt.and (hj.eventually_nhds.and hz.eventually_nhds))).exists
  have hfin := M.height_lt_top (whole X)
  obtain ⟨Y, hY, hd⟩ := M.exists_subvariety_of_immersion hfin Z.isClosed
    (hzt.mono fun _ h => h.2) hjt hft hit
  exact hd.trans ((sdim_strictMono hfin).monotone hY)

/-- Period dimension never exceeds the source dimension. Both
the model and the subvariety may be singular. -/
theorem period_le_sdim (Z : Subvariety X) : V.data.p Z ≤ sdim Z := by
  classical
  apply V.periodTest_le_sdim Z
  exact Nat.findGreatest_spec (Nat.zero_le _) (V.periodTest_zero Z.isIrreducible.1)

end Variation
end ZilberPink.Coordinates
