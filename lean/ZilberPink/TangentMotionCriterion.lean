import ZilberPink.TangentMotionPresentation
import ZilberPink.NormalizedFlag
import ZilberPink.ProjectionMotionCriterion

/-!
# An exact infinitesimal criterion for the open conjugate-trace hypothesis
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

open ScottMotion TubeModel ConjugateReturn

theorem integralSpectra_iff_solvable {w : Space d P.card}
    (R : Realization V (fun t => system d P.card (w,t))) (hs : scalarPart w = polePolynomial P)
    (hn : NormalSplit P (fun t => system d P.card (w,t)) d) :
    IntegralSpectra P (fun t => system d P.card (w,t)) ↔ SolvableTangents P w := by
  let x := defaultMark P
  obtain ⟨B,hb,hf⟩ := exists_adapted x R hn
  exact (omitsDisks_iff_spectra (x:=x) R hn.fitted.logarithmicEnds (analytic_image hn)).symm.trans
    (omissions_iff_solvable_of_adapted (defaultMark_algebraic P) R hs hn hb hf)

/-- This arithmetic assertion is open. The tangent space in the
test is defined using only the denominator and numerator of a
normalized equation. No relations involving a Hodge filtration
or a comparison to the Betti frame are used. -/
def InfinitesimalTest : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (d : Fin r → ℤ) (w : Space d P.card) (V : Variation (AffineLine.model P) r),
    Nonempty (Realization V (fun t => system d P.card (w,t))) → scalarPart w = polePolynomial P →
    NormalSplit P (fun t => system d P.card (w,t)) d → SolvableTangents P w

theorem infinitesimalTest_iff_integral : InfinitesimalTest ↔ IntegralConjugateTraces := by
  constructor
  · intro h
    apply traceTest_iff_integral.mp
    apply traceTest_iff_all.mpr
    intro P
    apply (omissionTest_iff_all P).mpr
    intro r V
    let x := defaultMark P
    obtain ⟨d,w,R,_,_,_,hs,hn,_⟩ := filtered_presentation V x
    exact (omitsDisks_iff_spectra R hn.fitted.logarithmicEnds (analytic_image hn)).mpr
      ((integralSpectra_iff_solvable R hs hn).mpr (h P r d w V ⟨R⟩ hs hn))
  rintro h P r d w V ⟨R⟩ hs hn
  exact (integralSpectra_iff_solvable R hs hn).mp (h P r V _ d ⟨R⟩ hn)

theorem analyticZilberPink_iff_rational_of_infinitesimal (h : InfinitesimalTest) :
    AnalyticZilberPink ↔ RationalPointTest :=
  analyticZilberPink_iff_rational_of_integral_traces (infinitesimalTest_iff_integral.mp h)

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
