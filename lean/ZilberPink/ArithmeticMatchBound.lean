import ZilberPink.ArithmeticFullMatches
import ZilberPink.RationalPointMatches

/-!
# Transferring optimal finiteness from varying arithmetic targets to one system
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation

variable {A : ModelObj} (V : WeightedVariation A.M 0)

theorem orbit_of_arithmeticFullMatches (h : RationalPointTest)
    (hm : ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches)) : V.V.OpenOrbitBound := by
  obtain ⟨B,W,_,hb,_,hw⟩ := V.nonmeagre_arithmeticFullMatches_iff.mp hm
  exact V.openOrbitBound_of_matches W (h.whole.finiteOptima B hb W.V) hw

theorem finiteOptima_of_arithmeticFullMatches (h : RationalPointTest)
    (hm : V.arithmeticFullMatches = univ) : V.V.FiniteOptima := by
  apply V.V.finiteOptima_iff_nondense_slices.mpr
  intro C f hf _ _ he
  let P := pullback hf V
  have ht : P.arithmeticFullMatches = univ := eq_univ_of_forall fun x =>
    (show f x ∈ V.arithmeticFullMatches from hm.ge (mem_univ _))
  have hh : P.V.OpenOrbitBound := P.orbit_of_arithmeticFullMatches h (by
    letI := C.M.locallyCompactSpace_points
    letI : Nonempty C.M.Points := Nonempty.map C.M.point inferInstance
    rw [ht,preimage_univ]
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
  exact hh.nondense he

end WeightedVariation
end
end ZilberPink.Coordinates
