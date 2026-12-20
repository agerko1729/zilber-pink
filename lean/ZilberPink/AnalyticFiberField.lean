import ZilberPink.AnalyticFiberSmall
import ZilberPink.StrataTubeEquations

/-!
# Uniform exceptional parameters in transcendence degree one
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

theorem small_exceptionalCoefficients (k : ℕ) : Small k (exceptionalCoefficients k) := by
  let E : Option ℕ → Set (Vec k) := fun j => match j with
    | none => exceptionalTuples k k
    | some d => thickSections (d:=d) (exceptionalTuples (k+d) (k+d))
  have hh (j) : Small k (E j) := by
    cases j with
    | none => exact small_exceptionalTuples _ _
    | some d => exact (small_exceptionalTuples (k+d) (k+d)).thickSections
  apply (Small.union hh).subset
  rintro t (ht|ht)
  · exact mem_iUnion_of_mem none ht
  obtain ⟨d,hd⟩ := mem_iUnion.mp ht
  exact mem_iUnion_of_mem (some d) hd

theorem exceptionalCoefficients_countable : (exceptionalCoefficients 1).Countable :=
  (small_exceptionalCoefficients 1).countable le_rfl

theorem no_exceptionalCoefficients : exceptionalCoefficients 0 = ∅ :=
  (small_exceptionalCoefficients 0).zero

theorem exceptionalCoefficients_pathConnected (k : ℕ) : IsPathConnected (exceptionalCoefficients k)ᶜ := by
  rw [show (exceptionalCoefficients k)ᶜ = univ \ exceptionalCoefficients k by ext; simp]
  exact
    (small_exceptionalCoefficients k).pathConnected isOpen_univ convex_univ univ_nonempty


end TubeModel
end
end ZilberPink.Coordinates
