import ZilberPink.PointDenseDrops
import ZilberPink.ProductUnfreeze

/-!
# Testing the point inequality without fixed summands
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation

open ModelObj
variable {B : ModelObj} {w : ℤ} (V C : WeightedVariation B.M w) (z : B.X)

theorem densePointDrop_sharedPower (h : (V.plus (C.freeze z)).V.DensePointDrop 1) (n : ℕ) :
    (V.sharedPower C z n).V.DensePointDrop n := by
  induction n with
  | zero => exact Variation.densePointDrop_zero (A := origin) _
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := V.shared_quotients C z n
    exact ih.product h h₁.representation h₂.representation

/-- The fixed contribution costs at most its orbit dimension once,
whereas the hypothesized defect drop increases by one in each slot. -/
theorem openPointBound_freeze_of_power {n : ℕ} (hn : C.V.pointOrbitRank z < n)
    (h : (origin.joint B V n).V.OpenPointBound) : (V.plus (C.freeze z)).V.OpenPointBound := by
  by_contra he
  have hd := V.densePointDrop_sharedPower C z ((Variation.densePointDrop_one_iff _).mpr he) n
  obtain ⟨O,ho,ho',hh⟩ := h
  obtain ⟨y,hY,hy⟩ := hd O ho ho'
  let A := origin.power B n
  let J := origin.joint B V n
  let K := C.constantOn z A
  have hc : K.V.data.a (whole A.X) = C.V.pointOrbitRank z := by
    obtain ⟨x,_,hx⟩ := (K.V.domain_isGreatest (whole A.X)).1
    exact hx.symm.trans (C.V.pullback_pointOrbitRank (A.M.regular_const B.M z) x)
  have h₁ : (J.plus K).V.data.a (whole A.X) ≤ J.V.data.a (whole A.X) + K.V.data.a (whole A.X) :=
    J.V.directSum_domain_le K.V (J.weight.trans K.weight.symm) _
  have h₂ := J.le_domain_plus K (point y)
  rw [J.V.domain_point,(J.plus K).V.domain_point] at h₂
  have h₃ : J.V.data.a (whole A.X) - J.V.pointOrbitRank y ≤ sdim (whole A.X) := hh y hY
  change (n : ℤ) ≤ (J.plus K).V.data.e (whole A.X) - (J.plus K).V.pointOrbitRank y at hy
  rw [Variation.source_defect_sdim] at hy
  omega

theorem openPointBound_fixed_of_power (hp : C.V.data.p (whole B.X) = 0) {n : ℕ}
    (hn : C.V.pointOrbitRank z < n) (h : (origin.joint B V n).V.OpenPointBound) :
    (V.plus C).V.OpenPointBound :=
  (V.openPointBound_freeze_of_power C z hn h).representation
    (quotient_plus (Variation.LocalHodgeQuotient.refl V.V) (C.freeze_quotient_of_period_zero B.smooth hp z)).representation

end WeightedVariation
end
end ZilberPink.Coordinates
