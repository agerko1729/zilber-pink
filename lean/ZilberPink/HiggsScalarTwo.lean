import ZilberPink.HiggsScalarFiltered
import ZilberPink.PhysicalIndexRankTwo

/-!
# Arithmetic filtered realizations in rank two on at most three punctures
-/

namespace ZilberPink.Fuchsian.Physical

open Coordinates AffineLine PlaneVariation LogDegree PlaneFlag

theorem filtered_rank_two {P : Finset ℂ} (V : Variation (model P) 2)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hd : P.card ≤ 2) (h : 0 < V.data.p (whole (Space P))) :
    ∃ (B : ℂ → Mat 2) (E : Realization V B), ArithmeticRegular P B ∧ LogarithmicEnds P B ∧
      ∀ z p, E.filtration z p = step V.label 1 p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨F⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  exact filtered_of_index hp (V.irreducible_two_of_period (smooth P) x h)
    ((positive_iff_index F x).mp (positive_two (normalSplit_of_splitting F).fitted hd))

end ZilberPink.Fuchsian.Physical
