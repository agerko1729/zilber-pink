import ZilberPink.PeriodOrderMoving
import ZilberPink.MultisectionMarking
import ZilberPink.MRCover

/-!
# A realization of the moving adjoint also handles the original fixed factor
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation.MonodromySplit

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    (D : V.MonodromySplit A.smooth z)

theorem rank_at (x : A.X) : V.monodromyDimension x = D.s := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth x
  rw [← E.rank_eq]
  obtain ⟨F,hF,_⟩ := D.loopInclusion_change E
  obtain ⟨G,hG,_⟩ := E.loopInclusion_change D
  have hu := LinearMap.finrank_le_finrank_of_injective (f := F.mulVecLin) hF
  have hv := LinearMap.finrank_le_finrank_of_injective (f := G.mulVecLin) hG
  simpa only [Module.finrank_pi,Fintype.card_fin] using le_antisymm hv hu

theorem moving_rank_at (x : A.X) : D.moving.variation.monodromyDimension x = D.s := by
  obtain ⟨E⟩ := D.moving.variation.exists_monodromySplit_smooth A.smooth z
  rw [E.rank_at]
  have hu := (LinearEquiv.ofBijective (D.movingBracket E z).mulVecLin (D.movingBracket_bijective E z)).finrank_eq
  simpa only [Module.finrank_pi,Fintype.card_fin] using hu.symm

variable (R : D.moving.variation.MovingLoopRealization A.smooth)

/-- The second splitting used by R may have a different base point. -/
theorem moving_of_realization :
    R.D.moving.variation.LocalHodgeRepresentation D.moving.variation := by
  obtain ⟨E⟩ := D.moving.variation.exists_monodromySplit_smooth A.smooth z
  obtain ⟨F,hF⟩ := (E.loopInclusion_change R.D).loopMap
  exact (E.representation_of_loopMap hF rfl).trans (D.moving_representation E)

def representedMoving : D.moving.weighted.RepresentedOnCover :=
  { R.represented with
    representation := R.represented.representation.trans ((D.moving_of_realization R).pullback R.map) }

theorem finiteOptima_of_movingRealization (h : R.B.ArithmeticJointFinite R.W) : V.FiniteOptima :=
  D.finite_of_representation (D.representedMoving R) h

end Variation.MonodromySplit
end
end ZilberPink.Coordinates
