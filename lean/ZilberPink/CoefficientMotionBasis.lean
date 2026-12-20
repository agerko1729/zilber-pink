import ZilberPink.HiggsScalarDerivation
import ZilberPink.StrataTubeIndependent

/-!
# Arithmetic derivations with prescribed partials on independent coordinates
-/

namespace ZilberPink.ArithmeticDerivation

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

local notation "K" => algebraicClosure ℚ ℂ

theorem independent_partial {k : ℕ} {a : Vec k} (h : AlgebraicIndependent ℚ a) (i : Fin k) :
    ∃ g : ArithmeticDerivation, ∀ j, g (a j) = if j = i then 1 else 0 := by
  have hi : AlgebraicIndepOn K id (Set.range a) :=
    (algebraicIndependent_subtype_range h.injective).mpr h.algebraicClosure
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hi
  let f := fun i : Fin k => (⟨a i,hsub (mem_range_self _)⟩ : s)
  have hf : Injective f := fun _ _ he => h.injective (congrArg Subtype.val he)
  obtain ⟨g,hg⟩ := basis_partial hs (f i)
  exact ⟨g,fun j => by simpa only [hf.eq_iff] using hg (f j)⟩
end
end ZilberPink.ArithmeticDerivation
