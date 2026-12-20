import ZilberPink.SpectrumCoverFinite
import ZilberPink.CoefficientMotionConclusion

/-!
# One polynomial rank certificate for each item in the finite list
-/

namespace ZilberPink.ScottMotion.RealSites

open Set Function Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered LogDegree PlaneVariation AffineLine TubeModel
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}

structure EquationChoice (V : Variation (model P) r) where
  d : Fin r → ℤ
  w : Equations.Space d P.card
  realization : Realization V (fun t => system d P.card (w,t))
  denominator : scalarPart w = polePolynomial P
  normalized : NormalSplit P (fun t => system d P.card (w,t)) d

def equation (V : Variation (model P) r) : EquationChoice V :=
  Classical.choice (by
    obtain ⟨d,w,R,hs,hn,_⟩ := Equations.exists_presentation V (defaultMark P)
    exact ⟨⟨d,w,R,hs,hn⟩⟩)

private theorem strip_of_unit {A : Mat r} (h : UnitSpectrum A) : Strip A := by
  intro v c hv he
  obtain ⟨q,hq,ht,rfl⟩ := h v c hv he
  rw [Complex.ratCast_re,abs_of_nonneg (by exact_mod_cast hq)]
  exact_mod_cast ht.le

theorem EquationChoice.degree_bound (C : EquationChoice V) (i : Fin r) :
    |C.d i| ≤ (r:ℤ)*(3*P.card+2) := by
  classical
  let A := fun t => system C.d P.card (C.w,t)
  choose U ha hu he using C.normalized.finite
  let R := fun z => if h : z ∈ P then U z h z else 0
  have hs (j k : Fin r) : LogDegree.Simple P (fun t => A t j k) (fun z => R z j k) := by
    refine ⟨fun z hz => LogDegree.analytic_entry (C.realization.analytic_connection hz) _ _,fun z hz => ?_⟩
    refine ⟨_,LogDegree.analytic_entry (ha z hz) j k,by simp [R,hz],?_⟩
    exact (he z hz).mono fun _ h => congrArg (fun M : Mat r => M j k) h
  have ht (z : ℂ) (hz : z ∈ P) : Strip (R z) := by
    simp only [R,dif_pos hz]
    exact strip_of_unit (hu z hz)
  obtain ⟨B,hb,hL,hf⟩ := C.normalized.endValue
  let D : LogDegree.Presentation P A C.d :=
    ⟨R,indices C.d - B 0,hs,ht,strip_of_unit hL,B,LogDegree.analytic_entry hb,by simp [indices],hf⟩
  exact D.bound i

theorem EquationChoice.certificate_iff (C : EquationChoice V) :
    RankCertificate P C.w ↔ SeparatedSpectrum.HasRealSamples V (defaultMark P) :=
  (integral_iff_certificate C.realization C.denominator C.normalized).symm.trans
    ((omitsDisks_iff_spectra C.realization C.normalized.fitted.logarithmicEnds (analytic_image C.normalized)).symm.trans
      (SeparatedSpectrum.hasRealSamples_iff (defaultMark_algebraic P)).symm)

/-- The ordinary conjugate trace test in terms of finite polynomial
certificates for a finite list of equations on each real configuration.
The degrees of the polynomials defining the relations are unrestricted. -/
def FiniteCertificates : Prop :=
  ∀ P, ∀ U ∈ testList P, 3 ≤ U.1 → RankCertificate P (equation U.2).w

theorem integral_iff_finiteCertificates : IntegralConjugateTraces ↔ FiniteCertificates := by
  rw [integral_iff_finiteLists]
  refine ⟨fun h P U hu _ => (equation U.2).certificate_iff.mpr (h P U hu),?_⟩
  intro h P U hu
  let C := equation U.2
  apply C.certificate_iff.mp
  by_cases hr : 3 ≤ U.1
  · exact h P U hu hr
  exact certificate_rank_two (by omega) C.realization C.denominator C.normalized

theorem analyticZilberPink_iff_rational_of_finiteCertificates (h : FiniteCertificates) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (integral_iff_finiteCertificates.mpr h)

end
end ZilberPink.ScottMotion.RealSites
