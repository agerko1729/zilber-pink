import ZilberPink.MatchSmallOrbit
import ZilberPink.SpinSweepRanks
import ZilberPink.FrozenPowerTest

/-!
# Forgetting period-zero data when matching a full Lie representation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

variable {U T : WeightedVariation A.M w} {W : WeightedVariation B.M w}

/-- Numerical orbit matching composes without representations or
isogenies between the intermediate fibers. -/
theorem Matches.via (h : Matches T W) (hm : ∀ x, gap U T x = 0) : Matches U W := by
  intro x
  obtain ⟨k,y,hy⟩ := h x
  let S := WeightedVariation.pullback (A.M.regular_const (origin.power B k).M y) (origin.joint B W k)
  have h₁ : (T.plus S).V.pointOrbitRank x = S.V.pointOrbitRank x := hy
  have h₂ : gap U (T.plus S) x ≤ gap U T x :=
    gap_le _ _ _ x (by rw [restriction_plus]; exact inf_le_left)
  have hr : (U.plus (T.plus S)).V.LocalHodgeRepresentation (U.plus S).V :=
    representation_plus (.refl U.V) (MovingField.right T S)
  have h₃ := (hr.preferred x).choose_spec.self.pointOrbitRank_le (A:=A)
  have h₄ := (gap_bounds U S x).1
  rw [hm x] at h₂
  unfold gap at h₂ h₄
  refine ⟨k,y,?_⟩
  change (U.plus S).V.pointOrbitRank x = S.V.pointOrbitRank x
  omega

variable {F C R : WeightedVariation A.M 0} {E : WeightedVariation B.M 0} {z : A.X}

/-- If the joint moving and fixed system accounts for the orbits
of the ambient system, its moving part alone matches any full
monodromy representation of that system. -/
theorem Matches.full (h : Matches R E) (hp : SpinSweep.Preserves U (R.plus C))
    (hc : C.V.data.p (whole A.X) = 0) (hr : U.V.LocalHodgeRepresentation F.V)
    (hf : F.V.FullMonodromyLie A.smooth z) : Matches F E := by
  let G := C.freeze z
  have ha : (R.plus C).V.LocalHodgeRepresentation (R.plus G).V :=
    representation_plus (.refl _) (C.quotient_freeze_of_period_zero A.smooth hc z).representation
  have hb : (R.plus G).V.LocalHodgeRepresentation (R.plus C).V :=
    representation_plus (.refl _) (C.freeze_quotient_of_period_zero A.smooth hc z).representation
  have hg : U.V.LocalHodgeRepresentation (F.plus (R.plus G)).V :=
    representation_pair hr (hp.represents.trans ha)
  have hm := ((hg.orbit_le (whole A.X)).trans_eq (hp.orbit _)).trans (hb.orbit_le _)
  have he := MovingField.omit_frozen F R G hf (C.V.freeze_transport z) hm
  apply h.via
  intro x
  letI := A.M.t1
  unfold gap
  rw [←Variation.domain_point,←Variation.domain_point,he,sub_self]

end ShortPower
end
end ZilberPink.Coordinates
