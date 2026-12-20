import ZilberPink.SpinSweepDivisors
import ZilberPink.MovingFieldRank
import ZilberPink.MatchingTensorFill
import ZilberPink.OwnEnvelopeRank

/-!
# Omitting period-zero factors after a rank-preserving representation

The comparison can go from the original system to its moving and
fixed parts. No inverse representation of the original system is needed.
-/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

variable {u v : ℤ}

structure Preserves (U : WeightedVariation B.M w) (V : WeightedVariation B.M u) : Prop where
  represents : U.V.LocalHodgeRepresentation V.V
  orbit : ∀ Y, U.V.data.a Y = V.V.data.a Y

namespace Preserves

variable {U U' : WeightedVariation B.M w} {V V' : WeightedVariation B.M u}
    {W : WeightedVariation B.M v}

theorem trans (h : Preserves U V) (k : Preserves V W) : Preserves U W :=
  ⟨h.represents.trans k.represents,fun Y => (h.orbit Y).trans (k.orbit Y)⟩

theorem of_both (h : U.V.LocalHodgeRepresentation V.V) (k : V.V.LocalHodgeRepresentation U.V) :
    Preserves U V := ⟨h,fun Y => le_antisymm (k.orbit_le Y) (h.orbit_le Y)⟩

theorem point_eq (h : Preserves U V) (x : B.X) : U.V.pointOrbitRank x = V.V.pointOrbitRank x := by
  letI := B.M.t1
  rw [←U.V.domain_point,←V.V.domain_point,h.orbit]

theorem plus (h : Preserves U V) (k : Preserves U' V') : Preserves (U.plus U') (V.plus V') := by
  refine ⟨representation_plus h.represents k.represents,fun Y => ?_⟩
  have he (x) := point_rank_plus_of_representation h.represents k.represents x (h.point_eq x) (k.point_eq x)
  simpa only [add_zero] using Variation.orbit_shift_of_points (c:=0) (fun x => sub_eq_zero.mpr (he x)) Y

theorem specials (h : Preserves U V) (hv : V.V.ArithmeticSpecials) : U.V.ArithmeticSpecials := by
  intro Y hY
  have he := U.V.special_eq_of_orbit_shift B.smooth (c:=0) (fun Z => (h.orbit Z).trans (add_zero _).symm)
  exact hv Y (he ▸ hY)

theorem joint {z : B.X} (D : U.V.MonodromySplit B.smooth z) : Preserves U D.joint :=
  ⟨representation_pair (U.V.endSubsystem_representation B.smooth z D.moving)
    (U.V.endSubsystem_representation B.smooth z D.fixed),fun Y => (D.orbit Y).symm⟩

theorem moving {z : B.X} (D : U.V.MonodromySplit B.smooth z)
    (hp : U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X)) : Preserves U D.moving.weighted :=
  ⟨U.V.endSubsystem_representation B.smooth z D.moving,congrFun (D.orbit_eq_of_filling hp).symm⟩

variable {A C : WeightedVariation B.M 0} {r : ℕ} {T : Variation B.M r} {z : B.X}
    (h : Preserves U (A.plus C)) (hc : C.V.data.p (whole B.X) = 0)
    (hq : U.V.LocalHodgeRepresentation T) (hw : T.weight = 0) (ht : T.FullMonodromyLie B.smooth z)

include h hc hq hw ht

theorem full_drop_le {Z Y : Subvariety B.X} (hle : Z ≤ Y) :
    T.data.a Y - T.data.a Z ≤ A.V.data.a Y - A.V.data.a Z := by
  let F : WeightedVariation B.M 0 := ⟨r,T,hw⟩
  let E := C.freeze z
  have ha : (A.plus C).V.LocalHodgeRepresentation (A.plus E).V :=
    representation_plus (.refl _) (C.quotient_freeze_of_period_zero B.smooth hc z).representation
  have hb : (A.plus E).V.LocalHodgeRepresentation (A.plus C).V :=
    representation_plus (.refl _) (C.freeze_quotient_of_period_zero B.smooth hc z).representation
  have hg : U.V.LocalHodgeRepresentation (F.plus (A.plus E)).V :=
    representation_pair hq (h.represents.trans ha)
  have hm := ((hg.orbit_le (whole B.X)).trans_eq (h.orbit _)).trans (hb.orbit_le _)
  have he := MovingField.omit_frozen F A E ht (C.V.freeze_transport z) hm
  have hi := (MovingField.left F A).increment B.smooth hle
  rw [he Y,he Z] at hi
  change A.V.data.a Z - T.data.a Z ≤ A.V.data.a Y - T.data.a Y at hi
  omega

theorem full_specials (ha : A.V.ArithmeticSpecials) : T.ArithmeticSpecials := by
  intro Z hZ
  apply ha Z
  intro Y hlt he
  have hi := h.full_drop_le hc hq hw ht hlt.le
  have hl := T.domain_lt_of_special_smooth B.smooth hZ hlt
  have hm := A.V.domain_eq_smooth B.smooth hlt.le he.symm
  omega

end Preserves
end
end ZilberPink.Coordinates.SpinSweep
