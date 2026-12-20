import ZilberPink.CoefficientMotionRank
import ZilberPink.TangentMotionCriterion
import ZilberPink.EllipticMotionConclusion

/-!
# Reducing the arithmetic transfer problem to rank certificates for individual equations
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open ScottMotion TubeModel
variable {w : Space d P.card}

theorem integral_iff_certificate
    (C : Realization V (fun t => system d P.card (w,t))) (hs : scalarPart w = polePolynomial P)
    (hn : NormalSplit P (fun t => system d P.card (w,t)) d) :
    IntegralSpectra P (fun t => system d P.card (w,t)) ↔ RankCertificate P w :=
  (integralSpectra_iff_solvable C hs hn).trans (solvable_iff_certificate w)

theorem certificate_rank_two (hr : r ≤ 2)
    (C : Realization V (fun t => system d P.card (w,t))) (hs : scalarPart w = polePolynomial P)
    (hn : NormalSplit P (fun t => system d P.card (w,t)) d) : RankCertificate P w :=
  (integral_iff_certificate C hs hn).mp (EllipticMotion.integral_spectra C hn.fitted.logarithmicEnds hr)

/-- One open sufficient hypothesis for reducing the conjecture to optimal
points on rational bases. Each individual certificate involves finitely
many polynomial identities and dimensions over the complex numbers. -/
def CertificateTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (d : Fin r → ℤ) (w : Space d P.card) (V : Variation (AffineLine.model P) r),
    3 ≤ r → Nonempty (Realization V (fun t => system d P.card (w,t))) → scalarPart w = polePolynomial P →
    NormalSplit P (fun t => system d P.card (w,t)) d → RankCertificate P w

theorem certificates_iff_integral : CertificateTest ↔ IntegralConjugateTraces := by
  rw [←infinitesimalTest_iff_integral]
  refine ⟨fun h P r d w V hC hs hn => (solvable_iff_certificate w).mpr ?_,fun h P r d w V _ hC hs hn =>
    (solvable_iff_certificate w).mp (h P r d w V hC hs hn)⟩
  by_cases hr : 3 ≤ r
  · exact h P r d w V hr hC hs hn
  obtain ⟨C⟩ := hC
  exact certificate_rank_two (by omega) C hs hn

theorem analyticZilberPink_iff_rational_of_certificates (h : CertificateTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (certificates_iff_integral.mp h)

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
