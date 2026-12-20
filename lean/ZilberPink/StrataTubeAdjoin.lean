import ZilberPink.StrataTubeField

/-!
# The relative algebraic closure of a finite tuple field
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

abbrev tupleField (a : Vec d) := IntermediateField.adjoin ℚ (range a)

theorem mem_generated_field (a : Vec d) (t : ℂ) :
    t ∈ generated a ↔ IsAlgebraic (tupleField a) t :=
  (mem_generated a t).trans IntermediateField.isAlgebraic_adjoin_iff.symm

theorem alg_mem_generated (a : Vec d) {t : ℂ} (h : IsAlgebraic ℚ t) : t ∈ generated a :=
  (mem_generated_field a _).mpr (show IsIntegral (tupleField a) t from h.isIntegral.tower_top).isAlgebraic

theorem mem_generated_self (a : Vec d) (i : Fin d) : a i ∈ generated a :=
  (AlgebraicIndependent.matroid ℚ ℂ).subset_closure (range a) (by simp) (mem_range_self i)

theorem generated_append (a : Vec k) (b : Vec d) : generated a ⊆ generated (Fin.append a b) := by
  apply (AlgebraicIndependent.matroid ℚ ℂ).closure_subset_closure
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castAdd _,Fin.append_left ..⟩

theorem generated_append_right (a : Vec k) (b : Vec d) (i : Fin d) : b i ∈ generated (Fin.append a b) := by
  simpa only [Fin.append_right] using mem_generated_self (Fin.append a b) (Fin.natAdd k i)

end TubeModel
end
end ZilberPink.Coordinates
