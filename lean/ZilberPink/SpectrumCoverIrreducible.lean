import ZilberPink.SpectrumCoverCertificates
import ZilberPink.SpectrumCoverPrimitive

/-!
# Polynomial rank certificates for the finite list of irreducible systems
-/

namespace ZilberPink.ScottMotion.RealSites

open Coordinates Fuchsian.Infinitesimal.Equations.Filtered TubeModel
noncomputable section

/-- One normalized equation for each rationally irreducible system in
the finite list on each punctured line. -/
def PrimitiveCertificates : Prop :=
  ∀ P, ∀ U ∈ primitiveList P, RankCertificate P (equation U.2).w

theorem integral_iff_primitiveCertificates : IntegralConjugateTraces ↔ PrimitiveCertificates := by
  rw [integral_iff_primitiveSamples]
  exact ⟨fun h P U hU => (equation U.2).certificate_iff.mpr (h P U hU),
    fun h P U hU => (equation U.2).certificate_iff.mp (h P U hU)⟩

theorem analyticZilberPink_iff_rational_of_primitiveCertificates (h : PrimitiveCertificates) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_primitiveCertificates.mpr h)

end
end ZilberPink.ScottMotion.RealSites
