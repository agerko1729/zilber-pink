import ZilberPink.CMFactorProduct
import ZilberPink.CMFix
import ZilberPink.CMSheets

/-!
# Integrality of a normalized singular modulus
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

/-- The diagonal modular product has a simple algebraic use. The
quadratic argument makes one factor zero. The nonsquare determinant
guarantees a surviving unit leading coefficient, so division by it
gives a monic equation over the ring of algebraic integers.
Compare Zagier, _Elliptic modular forms and their applications_,
Proposition 24 and its corollary. -/
theorem integral_J {z : ℂ} (hz : 0 < z.im) (hq : Coordinates.UpperCharts.QuadraticSlope z) :
    IsIntegral ℤ (J z) := by
  obtain ⟨N,hN,hn,A,hA,ha⟩ := exists_fix hz hq
  obtain ⟨t,ht,hF,hz'⟩ := modular_J.product hN
  obtain ⟨n,c,he,hc,hi⟩ := term_product hN hn t ht
  exact (generator hN).integral hF he hc hi hz (hz' A hA z hz ha)

end Delta
end
end ZilberPink.Legendre
