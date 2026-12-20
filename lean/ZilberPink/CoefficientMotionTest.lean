import ZilberPink.CoefficientMotionMatrix
import ZilberPink.CoefficientMotionTangent
import ZilberPink.TangentMotionCriterion

/-!
# A field-derivation criterion for integrality of ordinary conjugate traces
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

open ScottMotion Specialization

theorem solvable_iff_derivations (w : Space d P.card) :
    SolvableTangents P w ↔ ∀ δ : ArithmeticDerivation,
      unframedResponse P w (δ ∘ w) ∈ (unframedMatrix P w).mulVecLin.range := by
  constructor
  · intro h δ
    apply (polynomial_iff_in_range w _).mp
    exact h _ (δ.lies_in_tangent (coefficientTuple w))
  intro h a ha
  rw [←ArithmeticDerivation.range_evaluate] at ha
  obtain ⟨δ,he⟩ := ha
  have ht : coefficientTuple (δ ∘ w) = coefficientTuple a := he
  obtain ⟨hs,hm⟩ := parts_eq ht
  obtain ⟨Q,hQ,h⟩ := (polynomial_iff_in_range w _).mpr (h δ)
  refine ⟨Q,hQ,?_⟩
  simpa only [velocity,hs,hm] using h

/-- Field derivations act on the finite coefficient tuple only. They
are never differentiated in the analytic variable. -/
theorem integral_iff_derivations {w : Space d P.card}
    (C : Realization V (fun t => system d P.card (w,t))) (hs : scalarPart w = polePolynomial P)
    (hn : NormalSplit P (fun t => system d P.card (w,t)) d) :
    IntegralSpectra P (fun t => system d P.card (w,t)) ↔ ∀ δ : ArithmeticDerivation,
      unframedResponse P w (δ ∘ w) ∈ (unframedMatrix P w).mulVecLin.range :=
  (integralSpectra_iff_solvable C hs hn).trans (solvable_iff_derivations w)

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
