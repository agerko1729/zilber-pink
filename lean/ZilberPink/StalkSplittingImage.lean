import ZilberPink.StalkSplittingLevels

/-!
# The splitting choice preserves the chosen period map and its singular locus
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace StalkVariation

variable (D : StalkVariation M r) {H K : X → X → Mat r} (h : D.Splits H) (k : D.Splits K)

variable [IrreducibleSpace X] {z : X} {Γ : Subgroup (RationalChange r)}
    (hh : (D.system h).monodromyGroup z ≤ Γ) (hk : (D.system k).monodromyGroup z ≤ Γ)

theorem splitting_map : (D.system h).chosenPeriodMap hh = (D.system k).chosenPeriodMap hk := by
  letI := M.pathConnected_points
  funext x
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  rw [(D.system h).chosenPeriodMap_eq_class hh γ,(D.system k).chosenPeriodMap_eq_class hk γ]
  apply (flagClass_eq_iff D.label Γ _ _).mpr
  refine ⟨1,Γ.one_mem,fun p => ?_⟩
  rw [RationalChange.one_l,show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec,image_id]
  exact ((D.system k).step_transportedFrame γ p).trans
    ((congrArg (((D.system h).transportChange γ).l.mulVec '' ·) (D.splitting_step k h x p)).trans
      ((D.system h).step_transportedFrame γ p).symm)

theorem splitting_singular : (D.system h).hodgeSingular hh = (D.system k).hodgeSingular hk := by
  unfold Variation.hodgeSingular
  rw [D.splitting_domain h k]
  unfold Variation.domainSingular Variation.domainPeriodImage Variation.polarizedPeriodImage
  rw [D.splitting_map h k hh hk]
  rfl

end StalkVariation
end
end ZilberPink.Coordinates
