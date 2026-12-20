import ZilberPink.IntegerCertificateEquivalence
import ZilberPink.SpectrumCoverIrreducible

/-!
# Testing integer polynomial identities on a countable collection of prime ideals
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

open Cardinal ScottMotion

abbrev Code := Σ (r : ℕ) (d : Fin r → ℤ) (l : ℕ), Ideal (ZPoly d l)

private theorem countable_ideals (d : Fin r → ℤ) (l : ℕ) : Countable (Ideal (ZPoly d l)) := by
  haveI : Countable (ZPoly d l) := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  have h : Surjective (fun s : Finset (ZPoly d l) => Ideal.span (s : Set (ZPoly d l))) :=
    fun I => IsNoetherian.noetherian I
  exact h.countable

instance : Countable Code := by
  haveI (r : ℕ) (d : Fin r → ℤ) (l : ℕ) : Countable (Ideal (ZPoly d l)) := countable_ideals d l
  infer_instance

def passes (t : Code) : Prop := Accepts t.2.1 t.2.2.1 t.2.2.2

def code (w : Space d l) : Code := ⟨r,d,l,ideal w⟩

/-- Eligibility uses the actual polarized systems. Only the certificate,
not eligibility, is given by ideal membership over the integers. -/
def inputs : Set Code :=
  {t | ∃ P, ∃ U ∈ RealSites.primitiveList P, code (RealSites.equation U.2).w = t}

theorem countable_inputs : inputs.Countable := to_countable _

theorem integral_iff_inputs : TubeModel.IntegralConjugateTraces ↔ ∀ t ∈ inputs, passes t := by
  rw [RealSites.integral_iff_primitiveCertificates]
  constructor
  · rintro h _ ⟨P,U,hu,rfl⟩
    exact (certificate_iff _ (RealSites.equation U.2).denominator).mp (h P U hu)
  intro h P U hu
  let C := RealSites.equation U.2
  exact (certificate_iff _ C.denominator).mpr (h (code C.w) ⟨P,U,hu,rfl⟩)

theorem analyticZilberPink_iff_rational (h : ∀ t ∈ inputs, passes t) :
    AnalyticZilberPink ↔ RationalPointTest :=
  TubeModel.analyticZilberPink_iff_rational_of_integral_traces (integral_iff_inputs.mpr h)
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
