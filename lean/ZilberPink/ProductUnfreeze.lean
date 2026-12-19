import ZilberPink.ProductSharedFactor
import ZilberPink.EALow
import ZilberPink.FFPeriodZero

/-!
# A single ordinary power absorbs the loss from a fixed Hodge structure
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation

open ModelObj
variable {B : ModelObj} {w : ℤ} (V C : WeightedVariation B.M w) (z : B.X)

/-- A strict map of filtered Lie algebras cannot increase the orbit rank. -/
theorem le_domain_plus (Y : Subvariety B.X) : V.V.data.a Y ≤ (V.plus C).V.data.a Y := by
  have hp : (V.plus C).V.LocalHodgeRepresentation V.V :=
    (V.V.directSum_quotient_left C.V (V.weight.trans C.weight.symm)).representation
  obtain ⟨_,_,f,F,_,U,_,_,hx,_,he,_,he',_⟩ := hp.projectionRanks B.smooth (le_refl Y)
  exact sub_nonneg.mp (by rw [← he,← he',hx.rank_sub_image]; exact Filtered.rank_nonneg _ _)

/-- The fixed contribution costs at most its orbit dimension once,
whereas the hypothesized defect drop increases by one in each slot. -/
theorem openOrbitBound_freeze_of_power {n : ℕ} (hn : C.V.pointOrbitRank z < n)
    (h : (origin.joint B V n).V.OpenOrbitBound) : (V.plus (C.freeze z)).V.OpenOrbitBound := by
  by_contra he
  have hd := V.denseDrop_sharedPower C z ((Variation.denseDrop_one_iff _).mpr he) n
  obtain ⟨O,ho,ho',hh⟩ := h
  obtain ⟨Y,hY,hy⟩ := hd O ho ho'
  let A := origin.power B n
  let J := origin.joint B V n
  let K := C.constantOn z A
  have hc : K.V.data.a (whole A.X) = C.V.pointOrbitRank z := by
    obtain ⟨x,_,hx⟩ := (K.V.domain_isGreatest (whole A.X)).1
    exact hx.symm.trans (C.V.pullback_pointOrbitRank (A.M.regular_const B.M z) x)
  have h₁ : (J.plus K).V.data.a (whole A.X) ≤ J.V.data.a (whole A.X) + K.V.data.a (whole A.X) :=
    J.V.directSum_domain_le K.V (J.weight.trans K.weight.symm) _
  have h₂ := J.le_domain_plus K Y
  have h₃ : J.V.data.a (whole A.X) - J.V.data.a Y ≤ sdim (whole A.X) - sdim Y := hh Y hY
  change (n : ℤ) ≤ (J.plus K).V.data.e (whole A.X) - (J.plus K).V.data.e Y at hy
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim] at hy
  omega

theorem openOrbitBound_fixed_of_power (hp : C.V.data.p (whole B.X) = 0) {n : ℕ}
    (hn : C.V.pointOrbitRank z < n) (h : (origin.joint B V n).V.OpenOrbitBound) :
    (V.plus C).V.OpenOrbitBound :=
  (V.openOrbitBound_freeze_of_power C z hn h).representation B.smooth
    (quotient_plus (Variation.LocalHodgeQuotient.refl V.V) (C.freeze_quotient_of_period_zero B.smooth hp z)).representation

end WeightedVariation
end
end ZilberPink.Coordinates
