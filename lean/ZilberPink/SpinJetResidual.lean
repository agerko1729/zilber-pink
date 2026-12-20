import ZilberPink.SpinJetReduction
import ZilberPink.PoleSpectrumConclusion
import ZilberPink.IntegerCertificateCode

/-!
# Remaining ordinary trace tests in primitive rank six or rank at least eight
-/

namespace ZilberPink.ScottMotion.RealSites

open Coordinates Fuchsian Fuchsian.Infinitesimal.Equations.Filtered TubeModel
noncomputable section

theorem EquationChoice.certificate_le_three {P : Finset ℂ} {r : ℕ}
    {V : Variation (AffineLine.model P) r} (C : EquationChoice V) (h : r ≤ 3) :
    RankCertificate P C.w :=
  (integral_iff_certificate C.realization C.denominator C.normalized).mp
    (SpinSquare.integral_spectra_le_three C.realization C.normalized.fitted.logarithmicEnds h)

def remainingList (P : Finset ℂ) : Finset (Σ s, Variation (AffineLine.model P) s) :=
  (primitiveList P).filter (fun U => U.1 = 6 ∨ 8 ≤ U.1)

def RemainingCertificates : Prop :=
  ∀ P, ∀ U ∈ remainingList P, RankCertificate P (equation U.2).w

theorem integral_iff_remainingCertificates : IntegralConjugateTraces ↔ RemainingCertificates := by
  rw [integral_iff_primitiveCertificates]
  refine ⟨fun h P U hU => h P U (Finset.mem_filter.mp hU).1,?_⟩
  intro h P U hU
  rcases (primitiveList_systems hU).2.1 with h₃ | hr
  · exact (equation U.2).certificate_le_three h₃.le
  exact h P U (Finset.mem_filter.mpr ⟨hU,hr⟩)

theorem integral_iff_remainingSamples : IntegralConjugateTraces ↔
    ∀ P, ∀ U ∈ remainingList P, SeparatedSpectrum.HasRealSamples U.2 (defaultMark P) := by
  rw [integral_iff_remainingCertificates]
  exact ⟨fun h P U hU => (equation U.2).certificate_iff.mp (h P U hU),
    fun h P U hU => (equation U.2).certificate_iff.mpr (h P U hU)⟩

theorem analyticZilberPink_iff_rational_of_remainingCertificates (h : RemainingCertificates) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_remainingCertificates.mpr h)

theorem integral_iff_remainingCodes : IntegralConjugateTraces ↔
    ∀ t ∈ IntegerCertificate.inputs, t.1 = 6 ∨ 8 ≤ t.1 → IntegerCertificate.passes t := by
  refine ⟨fun h t ht _ => IntegerCertificate.integral_iff_inputs.mp h t ht,fun h => ?_⟩
  apply integral_iff_remainingCertificates.mpr
  intro P U hU
  obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hU
  let C := equation U.2
  exact (IntegerCertificate.certificate_iff _ C.denominator).mpr
    (h (IntegerCertificate.code C.w) ⟨P,U,hp,rfl⟩ hr)

namespace PoleData

def RemainingCertificates : Prop :=
  ∀ a : AllCases, a.2.2.val.1.val = 6 ∨ 8 ≤ a.2.2.val.1.val →
    RankCertificate (select a.2.2).P (equation (select a.2.2).V).w

theorem integral_iff_remainingCertificates : IntegralConjugateTraces ↔ RemainingCertificates := by
  rw [integral_iff_certificates]
  refine ⟨fun h a _ => h a,fun h a => ?_⟩
  let e := select a.2.2
  rcases (primitiveList_systems e.primitive).2.1 with h₃ | hr
  · exact (equation e.V).certificate_le_three h₃.le
  exact h a hr

theorem analyticZilberPink_iff_rational_of_remainingCertificates (h : RemainingCertificates) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_remainingCertificates.mpr h)

end PoleData
end
end ZilberPink.ScottMotion.RealSites
