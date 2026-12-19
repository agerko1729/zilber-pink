import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic

/-!
# Lipschitz tests on open planar domains

A locally Lipschitz test with compact support inside the
domain is globally Lipschitz. Local derivative bounds and
Rademacher's theorem apply on every compact subset.
-/

namespace ZilberPink.Energy.Weak

open Set Filter Metric MeasureTheory Function
open scoped Topology

noncomputable section

variable {U B : Set ℂ} {q v : ℂ → ℝ}

theorem compact_lipschitz (hU : IsOpen U) (hq : LocallyLipschitzOn U q)
    (hc : HasCompactSupport q) (hu : tsupport q ⊆ U) : ∃ K, LipschitzWith K q := by
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open hU hu
  let S := cthickening r (tsupport q)
  have hsub : tsupport q ⊆ S := self_subset_cthickening _
  obtain ⟨K,hK⟩ := (hq.mono hs).exists_lipschitzOnWith_of_compact hc.cthickening
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (hq.continuousOn.mono hu)
  let L : NNReal := max K (Real.toNNReal (M/r))
  have hb : M ≤ (L:ℝ)*r := (div_le_iff₀ hr).mp
    ((Real.le_coe_toNNReal (M/r)).trans (NNReal.coe_le_coe.mpr (le_max_right _ _)))
  have hd (x y : ℂ) (hx : x ∈ tsupport q) : dist (q x) (q y) ≤ (L:ℝ) * dist x y := by
    by_cases hy : y ∈ S
    · exact (hK.dist_le_mul _ (hsub hx) _ hy).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
    have he : r ≤ dist x y := le_of_not_gt fun h' =>
      hy (mem_cthickening_of_dist_le y x _ _ hx ((dist_comm y x).le.trans h'.le))
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hsub h')),dist_zero_right]
    exact (hM x hx).trans (hb.trans (mul_le_mul_of_nonneg_left he L.coe_nonneg))
  refine ⟨L,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  by_cases hx : x ∈ tsupport q
  · exact hd x y hx
  by_cases hy : y ∈ tsupport q
  · rw [dist_comm (q x),dist_comm x]; exact hd y x hy
  rw [image_eq_zero_of_notMem_tsupport hx,image_eq_zero_of_notMem_tsupport hy,dist_self]
  positivity

theorem local_mul (hq : LocallyLipschitzOn U q) (hv : LocallyLipschitzOn U v) :
    LocallyLipschitzOn U (fun x => q x * v x) := by
  apply locallyLipschitzOn_iff_restrict.mpr
  exact (show ContDiff ℝ 1 (fun t : ℝ × ℝ => t.1*t.2) by fun_prop).locallyLipschitz.comp
    (hq.restrict.prodMk hv.restrict)

theorem local_comp (hq : LocallyLipschitzOn U q) {f : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f (q x)) : LocallyLipschitzOn U (f ∘ q) := by
  intro x hx
  obtain ⟨K,S,hS,hK⟩ := hq hx
  obtain ⟨L,T,hT,hL⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨L*K,S ∩ q ⁻¹' T,inter_mem hS (hq.continuousOn x hx hT),
    hL.comp (hK.mono inter_subset_left) fun _ hy => hy.2⟩

theorem bounds_on_compact (hU : IsOpen U) (hq : LocallyLipschitzOn U q)
    (hc : IsCompact B) (hu : B ⊆ U) :
    (∃ K : NNReal, ∀ x ∈ B, ‖fderiv ℝ q x‖ ≤ K) ∧
      ∀ᵐ x ∂volume.restrict B, DifferentiableAt ℝ q x := by
  obtain ⟨r,hr,hs⟩ := hc.exists_cthickening_subset_open hU hu
  let S := cthickening r B
  obtain ⟨K,hK⟩ := (hq.mono hs).exists_lipschitzOnWith_of_compact hc.cthickening
  have he (x : ℂ) (hx : x ∈ B) : S ∈ 𝓝 x :=
    mem_of_superset (ball_mem_nhds x hr) (fun y hy => mem_cthickening_of_dist_le y x _ _ hx (mem_ball.mp hy).le)
  refine ⟨⟨K,fun x hx => norm_fderiv_le_of_lipschitzOn ℝ (he x hx) hK⟩,?_⟩
  filter_upwards [ae_restrict_mem hc.isClosed.measurableSet,
    ae_restrict_of_ae (hK.ae_differentiableWithinAt_of_mem (μ := volume))] with x hx hd
  exact (hd (mem_of_mem_nhds (he x hx))).differentiableAt (he x hx)

end
end ZilberPink.Energy.Weak
