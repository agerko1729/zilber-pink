import ZilberPink.MatchGeneratedSmall

/-!
# Pullback of a moving comparison to arbitrary smooth models
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

open SpinSweep
variable {C : ModelObj} {r : ℕ} {V : Variation A.M r} {E : WeightedVariation B.M 0}
    {f : C.X → A.X} (hf : C.M.RegularInCharts A.M f)

private theorem preserves_pull {u : ℤ} {U : WeightedVariation A.M w} {T : WeightedVariation A.M u}
    (h : Preserves U T) : Preserves (B:=C) (pullback hf U) (pullback hf T) := by
  refine ⟨h.represents.pullback hf,fun Y => ?_⟩
  have he (x : C.X) : (pullback hf U).V.pointOrbitRank x = (pullback hf T).V.pointOrbitRank x := h.point_eq (f x)
  exact (Variation.orbit_shift_of_points (c:=0) (fun x => sub_eq_zero.mpr (he x)) Y).trans (add_zero _)

theorem MovingMatch.pull (h : MovingMatch V E) : MovingMatch (A:=C) (V.pullback hf) E := by
  obtain ⟨z,D,hm⟩ := h
  let U : WeightedVariation A.M V.weight := ⟨r,V,rfl⟩
  have hr := preserves_pull hf (Preserves.joint (U:=U) D)
  have hc : (D.fixed.variation.pullback hf).data.p (whole C.X) = 0 := by
    rw [D.fixed.variation.pullback_period hf A.smooth]
    apply le_antisymm _ (Int.natCast_nonneg _)
    exact (D.fixed.variation.period_mono (le_whole _)).trans_eq D.zero
  let x := Classical.arbitrary C.X
  obtain ⟨H⟩ := (V.pullback hf).exists_monodromySplit_smooth C.smooth x
  refine ⟨x,H,?_⟩
  exact of_split (U:=pullback hf U) (R:=pullback hf D.moving.weighted)
    (C:=pullback hf D.fixed.weighted) hr hc (hm.pullback hf) (.refl _) H

theorem MovingMatch.finite_input (h : MovingMatch V E)
    (ht : ∀ j : ℕ, (j:ℤ) ≤ 2 → (origin.joint B E j).V.FiniteOptima)
    {T : Set A.X} (hc : IsClosed T) (ha : ∀ x ∈ T, V.pointOrbitRank x ≤ 2) :
    (optima V.data.e (inside T)).Finite := by
  letI := A.M.noetherian
  apply finite_optima_of_local_drops hc
  intro Y hY
  obtain ⟨S⟩ := A.exists_smoothPiece Y
  let W := V.pullback S.regular
  have he : W.data.a (whole S.B.X) ≤ 2 := by
    obtain ⟨x,_,hx⟩ := (W.domain_isGreatest (whole S.B.X)).1
    rw [←hx]
    exact ha _ (hY (S.range_val.subset ⟨x,rfl⟩).2)
  have hv : W.FiniteOptima := (h.pull S.regular).finite_small he ht
  exact S.source_drops_of_nondense V (W.numerical_nondense_of_finiteOptima hv)

end ShortPower
end
end ZilberPink.Coordinates
