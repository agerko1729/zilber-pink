import ZilberPink.BKUBalanceFinite
import ZilberPink.EllipticPowerTest

/-!
# All large losses when the represented period has smaller dimension

Here the smaller system need not have arithmetic special
subvarieties. Finiteness of its optima on the specified input
suffices. A pointwise elliptic decomposition in orbit dimension
at most two is one unconditional source of this finiteness.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation IrreducibleFactors
noncomputable section
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics)
    (L : List (WeightedVariation B.M w)) {s : ℕ} {U : Variation B.M s}
    (h : (sum L).V.LocalHodgeRepresentation U) (Y : Subvariety B.X)

include h in
/-- This covers the arithmetic point test itself when the
additional rank fits in the generic period fiber. -/
theorem bound_of_source_gap {arith : Prop} (hf : (optima U.data.e (inside (Y : Set B.X))).Finite)
    (hr : (sum L).V.relativeOrbitRank (B := B) U Y ≤ sdim Y - U.data.p Y) :
    Bound (B := B) L Y (PointExcess.drops arith (sum L).V Y 1) := by
  apply (bound_of_represented_period_drop L h Y hf).subset
  intro x hx
  have hp := h.relativeOrbitRank_nonneg (B := B) (point x)
  have hd := hx.2.2
  rw [Variation.source_defect_sdim] at hd
  unfold Variation.relativeOrbitRank at hp hr
  rw [Variation.domain_point, Variation.domain_point] at hp
  exact ⟨hx.1, by omega⟩

include h in
theorem bound_of_period_gap (hf : (optima U.data.e (inside (Y : Set B.X))).Finite)
    (hr : (sum L).V.relativeOrbitRank (B := B) U Y ≤ sdim (hb.envelope Y) - U.data.p Y) :
    Bound (B := B) L Y (PointExcess.drops False (sum L).V Y (cutoff hb Y)) := by
  apply (bound_of_represented_period_drop L h Y hf).subset
  intro x hx
  have hp := h.relativeOrbitRank_nonneg (B := B) (point x)
  have hd := hx.2.2
  unfold cutoff at hd
  rw [Variation.source_defect_sdim] at hd
  unfold Variation.relativeOrbitRank at hp hr
  rw [Variation.domain_point, Variation.domain_point] at hp
  exact ⟨hx.1, by omega⟩

theorem bound_of_elliptic_period_gap {T : WeightedVariation B.M 1}
    (ht : (sum L).V.LocalHodgeRepresentation T.V) (he : Legendre.Factors.PointDecomposable (A := B) T)
    (ha : T.V.data.a (whole B.X) ≤ 2)
    (hr : (sum L).V.relativeOrbitRank (B := B) T.V Y ≤ sdim (hb.envelope Y) - T.V.data.p Y) :
    Bound (B := B) L Y (PointExcess.drops False (sum L).V Y (cutoff hb Y)) :=
  bound_of_period_gap hb L ht Y (he.finiteOptima_of_domain_le_two ha _ Y.isClosed) hr

end
end ZilberPink.Coordinates.PairProjector
