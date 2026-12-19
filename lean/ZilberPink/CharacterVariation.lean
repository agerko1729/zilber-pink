import ZilberPink.CharacterRealization
import ZilberPink.MLSmooth
import ZilberPink.ZKWhole

/-!
# Integral initial characters of positive-period variations on punctured planes
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Coordinates.AffineLine Arithmetic

variable (X : Plane) {r : ℕ} (V : Variation (model X.P) r)

theorem semi_loops : (matrixRep (V.loopMatrices (classicalLine X.P) X.w)).IsSemisimpleRepresentation := by
  let z := (model X.P).value (classicalLine X.P X.w)
  haveI := V.semisimple_monodromy (smooth X.P) z
  let g := V.loopMatrices (classicalLine X.P) X.w
  let h := V.monodromyMatrices z
  have he : range g = range h := (V.loopMatrices_range _ _).trans (V.range_monodromyMatrices z).symm
  have hh : spanAlgebra (matrixRep g) = spanAlgebra (matrixRep h) := by
    apply Subalgebra.toSubmodule_injective
    rw [spanAlgebra_eq,spanAlgebra_eq]
    let t : Mat r → Module.End ℂ (Vec r) := Matrix.toLinAlgEquiv'
    change Submodule.span ℂ (range (t ∘ g)) = Submodule.span ℂ (range (t ∘ h))
    rw [range_comp,range_comp,he]
  apply (semisimple_spanAlgebra_iff _).mpr
  rw [hh]
  exact semisimple_spanAlgebra _

theorem initial_character (hp : 0 < V.data.p (whole (Space X.P))) :
    ∃ χ : X.G → ℤ, Realizes χ (V.loopMatrices (classicalLine X.P) X.w) ∧ Positive X r χ ∧
      value X r χ = AffineLine.wholeEnergy V X.w := by
  obtain ⟨χ,hχ⟩ := V.loopMatrices_integral_trace (classicalLine X.P) X.w
  have hs : Realizes (X := X) χ _ := ⟨semi_loops X V,hχ⟩
  have hh : Positive X r χ := ⟨_,hs,whole_energy_nonempty V X.w,(whole_positive_iff_period V X.w).mpr hp⟩
  exact ⟨χ,hs,hh,hh.energy_eq hs⟩

end
end ZilberPink.Energy.Characters
