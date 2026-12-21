import ZilberPink.BKUAnchorIncrementMark
import ZilberPink.BKUCrossIdeal
import ZilberPink.TransvectionGeneric

/-!
# Projections of the generic Lie algebra and of monodromy in one frame
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum
variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r) (W : Variation B.M s) (x : B.X)

/-- The two generic loci need not be compared by parallel transport.
Use each generic group arbitrarily near the center in turn. -/
theorem map_generic_lie {L : Mat r →ₗ[ℂ] Mat s} (h : B.M.Near x (V.ChartProjection W x x L)) :
    (lieSpace (V.rational_genericGroup B.smooth x)).map L = lieSpace (W.rational_genericGroup B.smooth x) := by
  have hv := (V.exists_genericGroup_near B.smooth h).1
  have hw := (W.exists_genericGroup_near B.smooth h).1
  apply le_antisymm
  · obtain ⟨y,⟨⟨hy,hz,he,_⟩,hw'⟩,_,hm⟩ := (V.exists_genericGroup_near B.smooth (h.and hw)).2
    have ht : V.chartLieSpace hy = lieSpace (V.rational_genericGroup B.smooth x) :=
      SetLike.coe_injective (congrArg lie hm)
    rw [←ht,he]
    exact lieSpace_mono _ _ (hw' (mem_univ y)).2
  obtain ⟨y,⟨⟨hy,hz,he,_⟩,hv'⟩,_,hm⟩ := (W.exists_genericGroup_near B.smooth (h.and hv)).2
  have ht : W.chartLieSpace hz = lieSpace (W.rational_genericGroup B.smooth x) :=
    SetLike.coe_injective (congrArg lie hm)
  rw [←ht,←he]
  exact Submodule.map_mono (lieSpace_mono _ _ (hv' (mem_univ y)).2)

variable (hw : V.weight = W.weight)

theorem generic_projections :
    let U := V.directSum W hw
    let G := lieSpace (U.rational_genericGroup B.smooth x)
    G.map (projLeft r s).l = lieSpace (V.rational_genericGroup B.smooth x) ∧
      G.map (projRight r s).l = lieSpace (W.rational_genericGroup B.smooth x) := by
  intro U G
  have hp := U.openPatch x x (U.covers x)
  constructor
  · apply U.map_generic_lie V x
    refine hp.mono fun y hy => ?_
    have hh : U.ChartQuotient V x x (projLeft r s) y := ⟨hy,hy.1,V.directSum_compatible_left W hw hy⟩
    exact hh.projection rfl
  apply U.map_generic_lie W x
  refine hp.mono fun y hy => ?_
  have hh : U.ChartQuotient W x x (projRight r s) y := ⟨hy,hy.2,V.directSum_compatible_right W hw hy⟩
  exact hh.projection hw

theorem monodromy_projections :
    let U := V.directSum W hw
    let H := lieSpace (U.rational_algebraicMonodromy x)
    H.map (projLeft r s).l = lieSpace (V.rational_algebraicMonodromy x) ∧
      H.map (projRight r s).l = lieSpace (W.rational_algebraicMonodromy x) := by
  intro U H
  have h₁ : U.LoopMap V x (projLeft r s).l := by
    intro γ
    rw [show (U.transportChange γ).l = _ from V.directSum_transport W hw γ]
    exact (projLeft r s).l_eq (project_left _ _)
  have h₂ : U.LoopMap W x (projRight r s).l := by
    intro γ
    rw [show (U.transportChange γ).l = _ from V.directSum_transport W hw γ]
    exact (projRight r s).l_eq (project_right _ _)
  exact ⟨h₁.map_lie,h₂.map_lie⟩

end
end ZilberPink.Coordinates.Variation
