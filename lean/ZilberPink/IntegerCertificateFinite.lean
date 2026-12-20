import ZilberPink.IntegerCertificateGenerators
import ZilberPink.IntegerCertificateMinors
import ZilberPink.IntegerCertificateCode

/-!
# A finite test of the integer relation ideal once generators are known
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

open ScottMotion LinearCertificate

def FiniteTest (S : Finset (ZPoly d l)) : Prop :=
  MinorTest (Ideal.span (S : Set _)) (generators S) (response d l) (correction d l)

theorem finiteTest_iff {u : Space d P.card} (hs : scalarPart u = polePolynomial P)
    {S : Finset (ZPoly d P.card)} (he : Ideal.span (S : Set _) = ideal u) :
    FiniteTest S ↔ Accepts d P.card (ideal u) := by
  rw [accepts_iff u hs,FiniteTest,he,ideal,minorTest_iff,correction_eval u hs,response_eval]
  constructor
  · intro h a ha
    exact (polynomial_iff_in_range u a).mpr (h ⟨a,(generators_ker u a S he).mpr ha,rfl⟩)
  rintro h _ ⟨a,ha,rfl⟩
  exact (polynomial_iff_in_range u a).mp (h a ((generators_ker u a S he).mp ha))

theorem integral_iff_minors {u : Space d P.card}
    (C : Realization V (fun z => system d P.card (u,z))) (hs : scalarPart u = polePolynomial P)
    (hn : NormalSplit P (fun z => system d P.card (u,z)) d)
    {S : Finset (ZPoly d P.card)} (he : Ideal.span (S : Set _) = ideal u) :
    IntegralSpectra P (fun z => system d P.card (u,z)) ↔ FiniteTest S :=
  (integral_iff C hs hn).trans (finiteTest_iff hs he).symm

/-- An arbitrary generating set for each eligible ideal suffices.
Determining which ideals are eligible is a separate issue. -/
def GeneratorTest : Prop :=
  ∀ t ∈ inputs, ∀ S : Finset (ZPoly t.2.1 t.2.2.1), Ideal.span (S : Set _) = t.2.2.2 → FiniteTest S

theorem inputs_iff_minors {t : Code} (ht : t ∈ inputs) {S : Finset (ZPoly t.2.1 t.2.2.1)}
    (he : Ideal.span (S : Set _) = t.2.2.2) : passes t ↔ FiniteTest S := by
  obtain ⟨P,U,_,rfl⟩ := ht
  exact (finiteTest_iff (RealSites.equation U.2).denominator he).symm

theorem integral_iff_generators : TubeModel.IntegralConjugateTraces ↔ GeneratorTest := by
  rw [integral_iff_inputs]
  constructor
  · exact fun h t ht S he => (inputs_iff_minors ht he).mp (h t ht)
  intro h t ht
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian t.2.2.2
  exact (inputs_iff_minors ht hS).mpr (h t ht S hS)
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
