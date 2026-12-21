import ZilberPink.BKUBalanceSupport
import ZilberPink.BKUAnchorPartition

/-!
# Pair denominators away from the dimension support
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation IrreducibleFactors
noncomputable section
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics)
    {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s} {Y : Subvariety B.X}

theorem Variation.LocalHodgeRepresentation.exceptional_empty_of_envelope_one
    (h : V.LocalHodgeRepresentation U) (hu : U.ArithmeticSpecials (B := B))
    (hr : V.relativeOrbitRank (B := B) U (hb.envelope Y) ≤ 1) :
    exceptional hb Y V = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, he⟩
  by_cases ha : Chow.DefinedOverAlgebraics B.M.chow {x}
  · rw [OwnEnvelope.excess_of_defined hb V ha] at he
    omega
  have hd := Variation.dimension_pos_of_not_defined hb ha
  have hl : ZilberPink.point x ≤ hb.envelope Y := singleton_subset_iff.mpr (hb.le_envelope Y hx.1)
  have hm := h.relativeOrbitRank_mono (B := B) (hb.envelope_le (hb.envelope_defined Y) hl)
  have hn := h.relativeOrbitRank_nonneg (B := B) (ZilberPink.point x)
  have hg := hu.gain_eq_relative (V := V) hb (ZilberPink.point x)
  rw [Variation.envelopeGain, V.domain_point] at hg
  rw [OwnEnvelope.excess, Variation.source_defect_sdim] at he
  omega

namespace PairProjector

variable (L : List (WeightedVariation B.M w)) (h : (sum L).V.LocalHodgeRepresentation U)
    (hu : U.ArithmeticSpecials (B := B)) (Y : Subvariety B.X)

include h hu in
/-- A single bound works on the entire intersection with the
arithmetic envelope of this point. -/
theorem bound_pointEnvelope_off_support {x : B.X}
    (hx : x ∈ PointExcess.drops False (sum L).V Y (cutoff hb Y))
    (ho : x ∉ (sum L).V.relativeSupport U hb Y) :
    Bound (B := B) L Y ((Y : Set B.X) ∩ (hb.envelope (ZilberPink.point x) : Set B.X)) := by
  have hd := hx.2.2
  unfold cutoff at hd
  rw [Variation.source_defect_sdim] at hd
  have ht := h.defect_drop_off_relativeSupport (B := B) hb hu hx.1 (by omega) ho
  have hl : hb.envelope (ZilberPink.point x) ≤ hb.envelope Y :=
    hb.envelope_le (hb.envelope_defined Y) (singleton_subset_iff.mpr (hb.le_envelope Y hx.1))
  have hm := (sdim_strictMono B.smooth.1).monotone hl
  rw [Variation.source_defect_sdim, Variation.source_defect_sdim] at ht
  exact bound_inter_arithmetic hb L Y (hb.envelope_defined _) (by omega)

include h hu in
theorem bound_off_support
    (hf : (optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y))).Finite) :
    Bound (B := B) L Y
      (PointExcess.drops False (sum L).V Y (cutoff hb Y) \ (sum L).V.relativeSupport U hb Y) := by
  apply (bound_fromArithmetic hb L Y hf).subset
  rintro x ⟨hd, ho⟩
  by_contra hn
  apply ho
  apply h.residual_subset_relativeSupport hb hu Y
  rw [residual_eq_diff]
  exact ⟨hd, hn⟩

include h hu in
theorem residual_bound_of_relative_one (hr : (sum L).V.relativeOrbitRank (B := B) U Y ≤ 1) :
    Bound (B := B) L Y ((sum L).V.residualDrops hb Y) := by
  rw [h.residual_empty_of_relative_one hb hu hr]
  exact ⟨0, fun _ hx => hx.elim⟩

include h hu in
theorem bound_of_relative_one (hr : (sum L).V.relativeOrbitRank (B := B) U Y ≤ 1)
    (hf : (optima (sum L).V.data.e (CMSweep.arithmeticInside B (hb.envelope Y))).Finite) :
    Bound (B := B) L Y (PointExcess.drops False (sum L).V Y (cutoff hb Y)) :=
  (bound_iff_residual hb L Y hf).mpr (residual_bound_of_relative_one hb L h hu Y hr)

end PairProjector
end
end ZilberPink.Coordinates
