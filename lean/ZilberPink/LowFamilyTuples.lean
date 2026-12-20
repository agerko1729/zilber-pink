import ZilberPink.LowFamilyCenters
import ZilberPink.HodgePatchesAux

/-!
# The exceptional parameters simultaneously over all ranks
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

variable {j : ℕ}

def lowGroup (q : ℕ) (d : Fin r → ℤ) (l b e : ℕ) (z : ℂ) (j : ℕ) : Set (Vec q) :=
  (aux d l b q ∘ base (size d l b q) r) ''
    lowCenters (primary d l b q) (universalQ d l b q) (universalB d l b q) (polesOf d l b q) e z (aux d l b q) j

def lowTuples (q j : ℕ) : Set (Vec q) :=
  ⋃ (r : ℕ) (d : Fin r → ℤ) (l : ℕ) (b : ℕ) (e : ℕ) (z : k₀), lowGroup q d l b e z j

theorem small_lowTuples (j : ℕ) : LowerDimension.Small j (lowTuples q j) := by
  haveI : Countable k₀ :=
    ((Algebraic.countable ℚ ℂ).mono (show (k₀ : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from
      fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  exact LowerDimension.Small.union fun _ => LowerDimension.Small.union fun _ => LowerDimension.Small.union fun _ =>
    LowerDimension.Small.union fun _ => LowerDimension.Small.union fun _ => LowerDimension.Small.union fun z =>
      small_lowCenters (mem_algebraicClosure_iff.mp z.property)

theorem lowGroup_subset (d : Fin r → ℤ) (l b e : ℕ) (hz : IsAlgebraic ℚ z) :
    lowGroup q d l b e z j ⊆ lowTuples q j := by
  intro y hy
  let x : k₀ := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  exact mem_iUnion_of_mem r (mem_iUnion_of_mem d (mem_iUnion_of_mem l
    (mem_iUnion_of_mem b (mem_iUnion_of_mem e (mem_iUnion_of_mem x hy)))))

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
