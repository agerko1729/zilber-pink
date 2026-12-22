import ZilberPink.PlaneCurves.Pencils
import ZilberPink.HeckeRatio.Matches

/-!
# Pair heights for maps with identical denominators

There is no generic independence hypothesis or finite exceptional set
in the following pair estimate. Only identity of the maps is excluded.
-/

namespace ZilberPink.Legendre.ModularValuation

open Polynomial ConjugateCount IncidenceCount CM.Node.HeckeTarget

/-- For two distinct functions with identical pole divisors, the first
invariant of an ordinary algebraic Hecke match has logarithmic Weil
height polynomial in its own degree, even for complex coefficients. -/
theorem common_poles_height (p q r : Polynomial ℂ) (hp : 0 < max p.natDegree r.natDegree)
    (hd : max p.natDegree r.natDegree = max q.natDegree r.natDegree)
    (hc : IsCoprime p r) (hc' : IsCoprime q r) (hne : p ≠ q) :
    ∃ (C : ℝ) (e : ℕ), ∀ t : ℂ, r.eval t ≠ 0 →
      let x := p.eval t/r.eval t
      let y := q.eval t/r.eval t
      IsAlgebraic ℚ x → IsAlgebraic ℚ y → relatedJ x y → x ∉ Andre.singular → polyHeight C e x := by
  obtain ⟨F,hF,hx,hy,hv,he⟩ := PencilForm.common_poles p q r hp rfl hd.symm hc hc' hne
  obtain ⟨C,e,h⟩ := plane_poly_height F hp hF hx hy hv
  exact ⟨C,e,fun t ht => h _ _ (he t ht)⟩

end ZilberPink.Legendre.ModularValuation

/-! ## Polynomial invariants -/

namespace ZilberPink.Legendre.ModularValuation

open Set Polynomial Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj
open IncidenceCount CM.Node.HeckeTarget
noncomputable section

/-- A height bound on the first ordinary matched invariant for arbitrary
complex polynomials. Algebraicity of the original parameter is unnecessary. -/
theorem equal_degree_pair_height (p q : Polynomial ℂ) (hp : 0 < p.natDegree)
    (hd : p.natDegree = q.natDegree) (hne : p ≠ q) :
    ∃ (C : ℝ) (e : ℕ), ∀ t : ℂ, IsAlgebraic ℚ (p.eval t) → IsAlgebraic ℚ (q.eval t) →
      relatedJ (p.eval t) (q.eval t) → p.eval t ∉ Andre.singular → polyHeight C e (p.eval t) := by
  simpa using common_poles_height p q 1 (by simpa using hp) (by simpa using hd)
    isCoprime_one_right isCoprime_one_right hne

end
end ZilberPink.Legendre.ModularValuation
