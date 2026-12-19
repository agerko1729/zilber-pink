import ZilberPink.StalkVariationInverse
import ZilberPink.PeriodOpenDrop

/-!
# Independence of generic orbit and period dimensions from a choice of splitting
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace StalkVariation

variable (D : StalkVariation M r) {H K : X → X → Mat r} (h : D.Splits H) (k : D.Splits K)

theorem splitting_quotient :
    (D.charts h).variation.LocalHodgeQuotient (D.charts k).variation := by
  refine ⟨rfl,fun x => ⟨x,x,MTQuotient.identity r,?_⟩⟩
  refine ((D.charts h).variation.openPatch x x (D.frames.covers (M.point x))).mono fun y hy => ?_
  have hb := (h x y hy).1
  have hc := (k x y hy).1
  have he := hb.piece_eq_of_step_eq hc (fun p => ((h x y hy).2 p).trans ((k x y hy).2 p).symm)
  refine ⟨hy,hy,fun u _ => ?_⟩
  change (1 : Mat r) * torusOperator D.weight D.label (H x y) u = torusOperator D.weight D.label (K x y) u * 1
  rw [one_mul,mul_one]
  exact torusOperator_eq_of_pieces_eq _ _ _ _ _ hb.basis hc.basis he u

variable [IrreducibleSpace X] (hs : M.Smooth)

theorem splitting_orbit :
    (D.charts h).variation.data.a = (D.charts k).variation.data.a :=
  funext fun Y => le_antisymm ((D.splitting_quotient k h).representation.orbit_le Y)
    ((D.splitting_quotient h k).representation.orbit_le Y)

include hs in
theorem splitting_period :
    (D.charts h).variation.data.p = (D.charts k).variation.data.p :=
  funext fun Y => le_antisymm ((D.splitting_quotient k h).representation.period_le hs Y)
    ((D.splitting_quotient h k).representation.period_le hs Y)

end StalkVariation
end
end ZilberPink.Coordinates
