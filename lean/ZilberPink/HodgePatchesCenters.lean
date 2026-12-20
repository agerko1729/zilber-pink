import ZilberPink.HodgePatchesAssemble
import ZilberPink.HodgePatchesTransfer
import ZilberPink.HodgeExceptionMove

/-!
# Countably many projected pieces suffice even when the markings vary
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

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

open ProjectionPatches
variable {A : Set (Vec q)} {f : Vec h → Vec q}

def contributors (W : Slots d l → Ring h) (Q B : FamilyMatrix h r) (v : Vec h → Fin l → ℂ)
    (e : ℕ) (z : ℂ) (f : Vec h → Vec q) (A : Set (Vec q)) : Set (Vec (h+r*r)) :=
  {y | ∃ (P : Finset ℂ) (x : punctured P) (V : Variation (AffineLine.model P) r)
    (p : Vec (h+r*r)) (n : ℕ) (C : Specialization.Chart p n) (N : Mat r)
    (S : Set (Path x x)) (_ : Fintype S) (H : HodgeChart C W Q B v e V x N S),
      x.val = z ∧ unmark N p = y ∧ (∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) ∧ H.contributes f A}

theorem contributors_integral (hy : y ∈ contributors W Q B v e z f A) : IntegralAt W v z y := by
  obtain ⟨P,x,V,p,n,C,N,S,hS,H,rfl,rfl,_,_⟩ := hy
  letI := hS
  exact H.integral_center

/-- One center controls the projection of every sufficiently
nearby contributing center in its specialization locus. The
variations and finite generating sets are allowed to vary. -/
theorem covered_contributors (hz : IsAlgebraic ℚ z) :
    Covered A ((f ∘ base h r) '' contributors W Q B v e z f A) := by
  apply covered_of_specialization
  rintro y ⟨P,x,V,p,n,C,N,S,hS,H,rfl,rfl,hf,ha⟩
  letI := hS
  obtain ⟨J,hJ,hI⟩ := H.integral_recover hz
  obtain ⟨K,hK,he⟩ := H.project_piece hz hf ha
  refine ⟨K,hK.covered,?_⟩
  filter_upwards [hI,hJ.eventually he] with y hI he hy hs
  obtain ⟨hl,hb⟩ := hI hs (contributors_integral hy)
  change f (base h r y) ∈ K
  rw [← hb]
  exact he hl

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
