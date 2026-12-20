import ZilberPink.StrataTubeUniform
import ZilberPink.BaireSliceMeagre
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# A single meagre exclusion on the coefficient tuple in all base dimensions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

def exceptionalSection (a : Vec k) (d : ℕ) : Set (Vec d) :=
  {x | Fin.append a x ∈ exceptionalTuples (k+d) (k+d)}

def exceptionalCoefficients (k : ℕ) : Set (Vec k) :=
  exceptionalTuples k k ∪ ⋃ d, {a | ¬ IsMeagre (exceptionalSection a d)}

theorem exceptionalCoefficients_meagre (k : ℕ) : IsMeagre (exceptionalCoefficients k) := by
  apply (exceptionalTuples_meagre k).1.union
  apply isMeagre_iUnion
  intro d
  let e := Fin.appendHomeomorph (X := ℂ) k d
  have h := (exceptionalTuples_meagre (k+d)).1.preimage_of_isOpenMap e.continuous e.isOpenMap
  exact Slices.meagre_sections h

theorem exceptionalSection_meagre {a : Vec k} (ha : a ∉ exceptionalCoefficients k) (d : ℕ) :
    IsMeagre (exceptionalSection a d) := by
  by_contra hn
  exact ha (.inr (mem_iUnion_of_mem d hn))

end TubeModel
end
end ZilberPink.Coordinates
