import ZilberPink.PermutedSpinTest

/-! Countable ordinary trace tests after removing rational ternary factors. -/

namespace ZilberPink.ScottMotion.RealSites

open Coordinates Fuchsian Fuchsian.SpinSquare.Permuted Fuchsian.Infinitesimal.Equations.Filtered TubeModel
noncomputable section

theorem integral_iff_residualSamples : IntegralConjugateTraces ↔
    ∀ P, ∀ U ∈ residualList P, SeparatedSpectrum.HasRealSamples U.2 (defaultMark P) := by
  rw [integral_iff_residualCertificates]
  exact ⟨fun h P U hU => (equation U.2).certificate_iff.mp (h P U hU),
    fun h P U hU => (equation U.2).certificate_iff.mpr (h P U hU)⟩

def residualCodes : Set IntegerCertificate.Code :=
  {t | ∃ P, ∃ U ∈ residualList P, IntegerCertificate.code (equation U.2).w = t}

theorem countable_residualCodes : residualCodes.Countable := Set.to_countable _

theorem integral_iff_residualCodes : IntegralConjugateTraces ↔ ∀ t ∈ residualCodes, IntegerCertificate.passes t := by
  rw [integral_iff_residualCertificates]
  constructor
  · rintro h _ ⟨P,U,hu,rfl⟩
    exact (IntegerCertificate.certificate_iff _ (equation U.2).denominator).mp (h P U hu)
  intro h P U hu
  let C := equation U.2
  exact (IntegerCertificate.certificate_iff _ C.denominator).mpr (h (IntegerCertificate.code C.w) ⟨P,U,hu,rfl⟩)

namespace PoleData

def ResidualCertificates : Prop :=
  ∀ a : AllCases, a.2.2.val.1.val = 6 ∨ 8 ≤ a.2.2.val.1.val →
    Residual (select a.2.2).V (defaultMark (select a.2.2).P) →
    RankCertificate (select a.2.2).P (equation (select a.2.2).V).w

theorem integral_iff_residualCertificates : IntegralConjugateTraces ↔ ResidualCertificates := by
  rw [integral_iff_remainingCertificates]
  refine ⟨fun h a hr _ => h a hr,fun h a hr => ?_⟩
  by_contra hn
  exact hn (h a hr (residual_of_certificate_failure (select a.2.2).primitive hn))

theorem analyticZilberPink_iff_rational_of_residualCertificates (h : ResidualCertificates) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_residualCertificates.mpr h)

end PoleData
end
end ZilberPink.ScottMotion.RealSites
