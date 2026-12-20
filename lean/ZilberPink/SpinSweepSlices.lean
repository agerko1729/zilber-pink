import ZilberPink.SpinSweepLists
import ZilberPink.SpinSliceThree

/-! Slicing special divisors while preserving both positive period ranks. -/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)

include ha in
theorem principal_of_lines
    (h : ∀ (P : Finset ℂ), (∀ z ∈ P, IsAlgebraic ℚ z) → TernaryPairs (ClosedFamily.plane P)) :
    TernaryPairs (obj p hp) := by
  intro U V hu hv
  have hk : (U.plus V).V.data.a (whole (obj p hp).X) ≤ 2 := by
    have hl := U.V.directSum_domain_le V.V (U.weight.trans V.weight.symm) (whole (obj p hp).X)
    have h₁ := U.V.domain_le_one_low_rank hu.1.le (whole (obj p hp).X)
    have h₂ := V.V.domain_le_one_low_rank hv.1.le (whole (obj p hp).X)
    exact hl.trans (by omega)
  apply pair_of_divisors (stable p ha hp) U V (arithmetic_specials_low_rank hp ha U.V hu.1.le)
    (arithmetic_specials_low_rank hp ha V.V hv.1.le) hk
  intro Y hY hd
  rw [dimension p hp] at hd
  let W : Bool → WeightedVariation (obj p hp).M 0 := fun a => cond a U V
  have hm (a : Bool) : 0 < (W a).V.data.p (whole (obj p hp).X) := by
    cases a
    · exact hv.2
    exact hu.2
  refine arithmetic_special_divisor hp ha (U.plus V).V (fun a => (W a).V) hm ?_ hY hd
  intro P f hf hP hg x hx
  have hi := h P hP (pullback hf U) (pullback hf V) ⟨hu.1,hg true⟩ ⟨hv.1,hg false⟩
  exact (AffineLine.singleton_defined_iff (AffineLine.stable_of_algebraic hP) x).mp (hi _ hx)

end
end ZilberPink.Coordinates.SpinSweep
