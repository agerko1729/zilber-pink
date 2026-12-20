import ZilberPink.SpectraSpecialLimit

/-!
# Specializing only the coefficients of the denominator and numerator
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

namespace IntegerCertificate
open ArithmeticDerivation.IntegerRelations

open ScottMotion GaugeFamily
variable {D : Finset ℂ}

private def universal (d : Fin r → ℤ) (l : ℕ) : Slots d l → MvPolynomial (Fin (size d l)) k₀ :=
  MvPolynomial.map (algebraMap ℤ k₀) ∘ indeterminates d l

private theorem bare (v : Space d l) :
    coefficientTuple (basis (universal d l) (coefficientTuple v)) = coefficientTuple v := by
  funext i
  change Specialization.value (coefficientTuple v) (MvPolynomial.map (algebraMap ℤ k₀)
    (indeterminates d l (slot d l i))) = coefficientTuple v i
  rw [indeterminates_slot,MvPolynomial.map_X]
  exact MvPolynomial.eval₂_X _ _ _

private theorem universal_eq (v : Space d l) :
    coeff (universal d l) (coefficientTuple v) = fun z => system d l (v,z) := by
  obtain ⟨hs,hm⟩ := parts_eq (bare v)
  funext z
  simp only [coeff,system,hs,hm]

/-- No Hodge realization, normalization, or squarefreeness is
required at the target. All relations in this statement have
coefficients in the algebraic numbers. -/
theorem integral_specializes {u v : Space d l} (hs : scalarPart u = polePolynomial P)
    (hi : IntegralSpectra P (fun z => system d l (u,z)))
    (hv : Specialization.Specializes (coefficientTuple u) (coefficientTuple v))
    (hd : Avoids v D) : IntegralSpectra D (fun z => system d l (v,z)) := by
  rw [← universal_eq v]
  have hu : IntegralSpectra P (coeff (universal d l) (coefficientTuple u)) := by rwa [universal_eq]
  apply integral_limit ((parts_eq (bare u)).1.trans hs) hu hv
  unfold Avoids
  rw [(parts_eq (bare v)).1]
  exact hd

theorem certified_specializes {u v : Space d P.card}
    (C : Realization V (fun z => system d P.card (u,z))) (hs : scalarPart u = polePolynomial P)
    (hn : NormalSplit P (fun z => system d P.card (u,z)) d) (hc : Accepts d P.card (ideal u))
    (hv : Specialization.Specializes (coefficientTuple u) (coefficientTuple v))
    (hd : Avoids v D) : IntegralSpectra D (fun z => system d P.card (v,z)) :=
  integral_specializes hs ((integral_iff C hs hn).mpr hc) hv hd
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
