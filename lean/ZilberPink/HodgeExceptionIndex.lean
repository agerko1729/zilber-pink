import ZilberPink.HodgeExceptionCenters
import ZilberPink.RealizedFamilyPacket

/-!
# Isolated projections of auxiliary tuples form one countable set in every dimension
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

def aux (d : Fin r → ℤ) (l b q : ℕ) (w : Vec (size d l b q)) : Vec q :=
  fun i => w (entryIdx d l b q (.inr (.inr i)))

theorem aux_read {b : ℕ} (W : Space d l) (U : Fin l → ℂ) (Q B : PolMat r) (u : Vec q) :
    aux d l b q (allData W U b Q B u) = u := funext fun i => read_extra (.inr (.inr i))

def isolatedValues (d : Fin r → ℤ) (l b q e : ℕ) (z : ℂ) : Set (Vec q) :=
  (aux d l b q ∘ base (size d l b q) r) ''
    centers (primary d l b q) (universalQ d l b q) (universalB d l b q) (polesOf d l b q) e z (aux d l b q)

def isolatedTuples (q : ℕ) : Set (Vec q) :=
  ⋃ (r : ℕ) (d : Fin r → ℤ) (l : ℕ) (b : ℕ) (e : ℕ) (z : k₀), isolatedValues d l b q e z

theorem countable_isolatedTuples (q : ℕ) : (isolatedTuples q).Countable := by
  haveI : Countable k₀ :=
    ((Algebraic.countable ℚ ℂ).mono (show (k₀ : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from
      fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  exact countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ =>
    countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ => countable_centers

theorem isolated_subset (d : Fin r → ℤ) (l b q e : ℕ) (hz : IsAlgebraic ℚ z) :
    isolatedValues d l b q e z ⊆ isolatedTuples q := by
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
