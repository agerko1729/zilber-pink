import ZilberPink.BKUReturnSpecials
import ZilberPink.SlopeMonodromyDimension

/-!
# Separating arbitrary period-zero summands

The same two representation directions used in EllipticFieldSeparated
apply in any pure weight. No arithmetic data for the fixed part are
required.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {w : ℤ}

def Separated (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w) : Prop :=
  ∃ (L : List (WeightedVariation B.M w)) (C : WeightedVariation B.M w),
    (∀ U ∈ L, Origin hb U) ∧ C.V.data.p (whole B.X) = 0 ∧
    W.V.LocalHodgeRepresentation (sum L).V ∧ ((sum L).plus C).V.LocalHodgeRepresentation W.V

namespace Separated

variable {W U : WeightedVariation B.M w}

theorem of_origins (L : List (WeightedVariation B.M w)) (hL : ∀ T ∈ L, Origin hb T) : Separated hb (sum L) :=
  ⟨L,empty B.M w,hL,rfl,.refl _,MovingField.left _ _⟩

theorem plus_origin (hu : Origin hb U) (h : Separated hb W) : Separated hb (U.plus W) := by
  obtain ⟨L,C,hL,hc,hW,hw⟩ := h
  have hk : ∀ T ∈ U :: L, Origin hb T := by
    intro T ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hu
    exact hL T ht
  refine ⟨U :: L,C,hk,hc,representation_plus (.refl _) hW,?_⟩
  let V := sum L
  have hl := MovingField.left (U.plus V) C
  have hr := MovingField.right (U.plus V) C
  exact representation_pair (hl.trans (MovingField.left U V))
    ((representation_pair (hl.trans (MovingField.right U V)) hr).trans hw)

theorem plus_fixed (hu : U.V.data.p (whole B.X) = 0) (h : Separated hb W) : Separated hb (U.plus W) := by
  obtain ⟨L,C,hL,hc,hW,hw⟩ := h
  have hp : (U.plus C).V.data.p (whole B.X) = 0 := by
    rw [← JointGrowth.slope_zero_iff,JointGrowth.slope_plus_fixed U C hc (whole B.X).isIrreducible.1]
    exact (JointGrowth.slope_zero_iff U _).mpr hu
  refine ⟨L,U.plus C,hL,hp,(MovingField.right U W).trans hW,?_⟩
  have hl := MovingField.left (sum L) (U.plus C)
  have hr := MovingField.right (sum L) (U.plus C)
  exact representation_pair (hr.trans (MovingField.left U C))
    ((representation_pair hl (hr.trans (MovingField.right U C))).trans hw)

theorem of_list (L : List (WeightedVariation B.M w))
    (hL : ∀ T ∈ L, Origin hb T ∨ T.V.data.p (whole B.X) = 0) : Separated hb (sum L) := by
  induction L with
  | nil => exact of_origins _ (by simp)
  | cons U L ih =>
    have hh := ih fun T hT => hL T (List.mem_cons_of_mem _ hT)
    rcases hL U (List.mem_cons_self ..) with hu | hu
    · exact plus_origin hu hh
    exact plus_fixed hu hh

theorem of_small (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (hL : ∀ T ∈ L, T.V.data.a (whole B.X) ≤ 1 ∨ T.V.data.p (whole B.X) = 0) :
    Separated hb (sum L) := by
  apply of_list
  intro T hT
  by_cases hp : T.V.data.p (whole B.X) = 0
  · exact .inr hp
  have hd := (hL T hT).resolve_right hp
  have hn : 0 ≤ T.V.data.p (whole B.X) := Int.natCast_nonneg _
  exact .inl (Origin.self hb ⟨by omega,hd⟩)

end Separated
end
end ZilberPink.Coordinates.RankOneProducts
