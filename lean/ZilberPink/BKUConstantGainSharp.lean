import ZilberPink.BKUReturnProductRank
import ZilberPink.BKUAnchorGain
import ZilberPink.ZFFreeze
import ZilberPink.FrozenPowerPeriod

/-!
# Sharpness of the constant orbit allowance

A generic point can be chosen with full arithmetic envelope.
Freezing its fiber makes the orbit gain at that point equal to
the entire orbit dimension of the frozen fiber, provided monodromy
accounts for the original generic orbit dimension.
-/

namespace ZilberPink.Coordinates.ConstantGain

open Set
noncomputable section

variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (V : WeightedVariation B.M w)

theorem freeze_rank (x : B.X) (Y : Subvariety B.X) :
    (V.freeze x).V.data.a Y = V.V.pointOrbitRank x := by
  obtain ⟨y,_,he⟩ := ((V.freeze x).V.domain_isGreatest Y).1
  exact he.symm.trans (V.V.pullback_pointOrbitRank (B.M.regular_const B.M x) y)

include hb in
theorem freeze_arithmetic (x : B.X) : (V.freeze x).V.ArithmeticSpecials :=
  (Variation.arithmeticSpecials_iff_envelope hb).mpr (fun Y => (freeze_rank V x _).trans (freeze_rank V x Y).symm)

theorem exists_sharp_freeze (hm : V.V.OrbitFromMonodromy) (ha : 0 < V.V.data.a (whole B.X)) :
    ∃ x : B.X, hb.envelope (ZilberPink.point x) = whole B.X ∧
      V.V.pointOrbitRank x = V.V.data.a (whole B.X) ∧
      (V.V.frozenPair x).envelopeGain hb (ZilberPink.point x) = (V.freeze x).V.data.a (whole B.X) ∧
      ¬ (V.V.frozenPair x).ArithmeticSpecials := by
  obtain ⟨x,_,he,hr⟩ := V.V.exists_point_envelope_max hb (whole B.X)
  have hh : hb.envelope (ZilberPink.point x) = whole B.X :=
    he.trans (le_antisymm (le_whole _) (hb.le_envelope _))
  let T := V.V.frozenPair x
  have ht : T.data.a (whole B.X) = V.V.pointOrbitRank x + V.V.data.a (whole B.X) :=
    V.V.frozen_sum_rank (A:=B) (B:=B) V.V rfl hm x
  have hp : T.data.a (ZilberPink.point x) = V.V.pointOrbitRank x :=
    (T.domain_point x).trans (V.V.frozenPair_point x)
  refine ⟨x,hh,hr,?_,?_⟩
  · change T.envelopeGain hb _ = _
    rw [Variation.envelopeGain,hh,ht,hp,freeze_rank,hr]
    omega
  intro hd
  have h : T.data.a (hb.envelope (ZilberPink.point x)) = T.data.a (ZilberPink.point x) :=
    hd.domain_envelope hb _
  rw [hh,ht,hp] at h
  omega

end
end ZilberPink.Coordinates.ConstantGain
