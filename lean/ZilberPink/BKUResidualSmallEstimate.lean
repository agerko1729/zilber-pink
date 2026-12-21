import ZilberPink.BKUResidualSmallCert
import ZilberPink.BKUResidualSmallList
import ZilberPink.BKUAnchorEstimate

/-!
# The rational point test using residual pairs with a large factor

The arithmetic point estimate stays unchanged. The other
estimate concerns only inputs with enough orbit dimension
remaining after projection onto the joint small factors.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation IrreducibleFactors AffinePrincipal
noncomputable section
variable {B : ModelObj} {w : ℤ}

/-- A single upper bound on clearing denominators. A distinct
partner must leave some loss unaccounted for on its own. -/
def LargePairBound (hb : B.M.StableOverAlgebraics) (L : List (WeightedVariation B.M w))
    (Y : Subvariety B.X) : Prop :=
  ∃ N, ∀ x ∈ (sum L).V.residualDrops hb Y,
    ∃ U ∈ L, 1 < U.V.data.a (whole B.X) ∧ ∃ T ∈ L, 0 < PairLoss.directed U T (point x) Y ∧
      GradingProjector.Cert (M:=B) (U.plus T).V x N ((U.plus T).V.data.a Y - 1)

theorem OutsideBound.large {hb : B.M.StableOverAlgebraics} {L : List (WeightedVariation B.M w)}
    {Y : Subvariety B.X} (h : OutsideBound hb L (smallFactors (B:=B) L) Y) : LargePairBound hb L Y := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun x hx => ?_⟩
  have hl := hx.2.1
  obtain ⟨U,hu,hn,T,ht,he,hc⟩ := (hN x hx).pair (by omega)
  exact ⟨U,hu,lt_of_not_ge fun h => hn ((mem_smallFactors L U).mpr ⟨hu,h⟩),T,ht,he,hc⟩

theorem LargePairBound.bound {hb : B.M.StableOverAlgebraics} {L : List (WeightedVariation B.M w)}
    {Y : Subvariety B.X} (h : LargePairBound hb L Y) : Bound (B:=B) L Y ((sum L).V.residualDrops hb Y) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨U,hu,_,T,ht,_,hc⟩ := hN x hx
  exact ⟨U,hu,T,ht,hc⟩

/-- The nonternary and large summands need not be the same.
The generic orbit dimension in the last inequality is joint. -/
def ResidualLargeEstimate : Prop :=
  ∀ (d : ℕ) (q : RationalPolynomial d) (hq : q ≠ 0), let A := obj (rationalMap d q) (rationalMap_ne hq)
    let hb := CMSweep.stable_open q hq
    ∀ (z : A.X) (Y : Subvariety A.X) (L : List (WeightedVariation A.M 0)), 0 < d → L.Nodup →
      L.length ≤ 2 * ((sdim (hb.envelope Y)).toNat + 1) → (∀ T ∈ L, Factor (B:=A) z T) →
      (∃ T ∈ L, ¬ SpinProduct.FullTernary (A:=A) T.V) → (∃ U ∈ L, 1 < U.V.data.a (whole A.X)) →
      sdim (hb.envelope Y) < (sum L).V.data.a Y →
      max 1 (sdim (hb.envelope Y) - (sum (smallFactors (B:=A) L)).V.data.p (hb.envelope Y)) <
        (sum L).V.data.a Y - (sum (smallFactors (B:=A) L)).V.data.a Y →
      LargePairBound (B:=A) hb L Y

theorem ResidualLargeEstimate.residual (h : ResidualLargeEstimate) : ResidualDropEstimate := by
  intro d q hq A hb z Y L hd hn hl hfac ht hr
  have hp (U) (hu : U ∈ L) := (hfac U hu).positive
  by_cases hne : ((sum L).V.residualDrops (B:=A) hb Y).Nonempty
  swap
  · exact ⟨0,fun x hx => (hne ⟨x,hx⟩).elim⟩
  obtain ⟨x,hx⟩ := hne
  obtain ⟨U,hu,hU,_⟩ := residual_large_pair (B:=A) hb L hp hx
  refine (h d q hq z Y L hd hn hl hfac ht ⟨U,hu,hU⟩ hr (lt_of_not_ge fun hg => ?_)).bound
  rw [residual_empty_of_small_gap (B:=A) hb L hp hg] at hx
  exact hx

/-- Under the rational point test, simultaneous directed
contributions admit one denominator bound, even for long lists. -/
theorem outside_of_rationalPointTest (h : RationalPointTest)
    {d : ℕ} (q : RationalPolynomial d) (hq : q ≠ 0) :
    let A := obj (rationalMap d q) (rationalMap_ne hq)
    ∀ (L : List (WeightedVariation A.M w)) (Y : Subvariety A.X),
      (∀ U ∈ L, 0 < U.V.data.p (whole A.X)) →
        OutsideBound (B:=A) (CMSweep.stable_open q hq) L (smallFactors (B:=A) L) Y := by
  intro A L Y hp
  let hb := CMSweep.stable_open q hq
  exact outside_of_finite (B:=A) hb L _ (smallFactors_subset (B:=A) L) (small_specials (B:=A) hb L hp) Y
    (h.finiteOptima q hq (sum L).V _ Y.isClosed)

theorem rational_iff_large_residual :
    RationalPointTest ↔ ArithmeticEstimate ∧ ResidualLargeEstimate := by
  constructor
  · intro h
    refine ⟨(rational_iff_estimates.mp h).1,?_⟩
    intro d q hq A hb z Y L _ _ _ hfac _ _ _ _
    exact (outside_of_rationalPointTest h q hq L Y (fun U hu => (hfac U hu).positive)).large
  rintro ⟨ha,h⟩
  exact rational_iff_residual_drops.mpr ⟨ha,h.residual⟩

end
end ZilberPink.Coordinates.PairProjector
