import ZilberPink.MovingFieldGeneric
import ZilberPink.AAJPair
import ZilberPink.ZFFreeze
import ZilberPink.MXSlots
import ZilberPink.MKAdjoint
import ZilberPink.ArithmeticGainDrops

/-!
# Rank drops of a full weight-zero representation

If a direct sum locally represents a full weight-zero
system, its factor of period rank zero can be omitted when
bounding the orbit rank drop between two subvarieties.
The factor is free to have nonarithmetic constant periods.
-/

namespace ZilberPink.Coordinates.MovingField

open WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} {r : ℕ} {z : B.X}

def adjoint (W : WeightedVariation B.M w) : WeightedVariation B.M 0 :=
  ⟨_,W.V.endomorphisms,rfl⟩

variable (W C : WeightedVariation B.M w)

private theorem freeze_adjoint (u : B.X) (Y : Subvariety B.X) :
    (W.plus (C.freeze u)).V.data.a Y = ((adjoint W).plus ((adjoint C).freeze u)).V.data.a Y := by
  have hw : W.V.LocalHodgeRepresentation (adjoint W).V := W.V.representation_endomorphisms
  have hc : C.V.LocalHodgeRepresentation (adjoint C).V := C.V.representation_endomorphisms
  have he (x : B.X) : (W.plus (C.freeze u)).V.pointOrbitRank x =
      ((adjoint W).plus ((adjoint C).freeze u)).V.pointOrbitRank x :=
    point_rank_plus_of_representation hw (representation_freeze hc u) x
      (W.V.endomorphisms_pointOrbitRank x).symm (C.V.endomorphisms_pointOrbitRank u).symm
  simpa only [add_zero] using Variation.orbit_shift_of_points (c:=0) (fun x => sub_eq_zero.mpr (he x)) Y

variable {T : Variation B.M r} (hw : T.weight = 0) (ht : T.FullMonodromyLie B.smooth z)
    (hc : C.V.data.p (whole B.X) = 0) (hq : (W.plus C).V.LocalHodgeRepresentation T)

include hw ht hc hq

theorem gain_zero (Y : Subvariety B.X) :
    (T.directSum W.V.endomorphisms hw).data.a Y = W.V.data.a Y := by
  let A : WeightedVariation B.M 0 := ⟨r,T,hw⟩
  let U := adjoint W
  let D := (adjoint C).freeze z
  let K := W.plus (C.freeze z)
  have hK : K.V.LocalHodgeRepresentation (W.plus C).V :=
    representation_plus (.refl _) (C.freeze_quotient_of_period_zero B.smooth hc z).representation
  have hW : W.V.LocalHodgeRepresentation U.V := W.V.representation_endomorphisms
  have hC : C.V.LocalHodgeRepresentation (adjoint C).V := C.V.representation_endomorphisms
  have hD : K.V.LocalHodgeRepresentation (U.plus D).V := representation_plus hW (representation_freeze hC z)
  have hA : K.V.LocalHodgeRepresentation (A.plus (U.plus D)).V := representation_pair (hK.trans hq) hD
  have he : (A.plus (U.plus D)).V.data.a (whole B.X) ≤ (U.plus D).V.data.a (whole B.X) :=
    (hA.orbit_le (whole B.X)).trans_eq (freeze_adjoint W C z _)
  exact (omit_frozen A U D ht ((adjoint C).V.freeze_transport z) he Y).trans (W.V.endomorphisms_orbit Y)

theorem drop_le {Z Y : Subvariety B.X} (h : Z ≤ Y) :
    T.data.a Y - T.data.a Z ≤ W.V.data.a Y - W.V.data.a Z := by
  have he := (T.directSum_quotient_left W.V.endomorphisms hw).representation.increment B.smooth h
  rw [gain_zero W C hw ht hc hq Y,gain_zero W C hw ht hc hq Z] at he
  omega

theorem special_subset : T.data.special ⊆ W.V.data.special := by
  intro Z hZ Y hlt he
  have hh := drop_le W C hw ht hc hq hlt.le
  rw [W.V.domain_eq_smooth B.smooth hlt.le he.symm,sub_self] at hh
  have hm := T.domain_mono hlt.le
  exact hZ Y hlt ((T.domain_eq_iff_group_eq_smooth B.smooth hlt.le).mp (by omega)).symm

theorem arithmeticSpecials (h : W.V.ArithmeticSpecials) : T.ArithmeticSpecials :=
  fun Y hY => h Y (special_subset W C hw ht hc hq hY)

theorem optima_subset (A : Set (Subvariety B.X)) : optima T.data.e A ⊆ optima W.V.data.e A := by
  apply optima_subset_of_increments
  intro Z _ Y _ hlt
  have hi := drop_le W C hw ht hc hq hlt.le
  change (T.data.a Y - sdim Y) - (T.data.a Z - sdim Z) ≤
    (W.V.data.a Y - sdim Y) - (W.V.data.a Z - sdim Z)
  omega

theorem finiteOptima (h : W.V.FiniteOptima) : T.FiniteOptima :=
  fun A hA => (h A hA).subset (optima_subset W C hw ht hc hq (inside A))

end
end ZilberPink.Coordinates.MovingField
