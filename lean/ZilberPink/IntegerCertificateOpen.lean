import ZilberPink.IntegerCertificateEquivalence

/-!
# Stability of an integer identity on a principal open subset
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

theorem Accepts.near {I : Ideal (ZPoly d l)} (h : Accepts d l I) :
    ∃ c ∉ I, ∀ J : Ideal (ZPoly d l), I ≤ J → c ∉ J → Accepts d l J := by
  obtain ⟨g,hg,c,hc,X,Y,h⟩ := h
  exact ⟨c,hc,fun J hJ hd => ⟨g,fun i => hJ (hg i),c,hd,X,Y,fun i j => hJ (h i j)⟩⟩
end IntegerCertificate

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
