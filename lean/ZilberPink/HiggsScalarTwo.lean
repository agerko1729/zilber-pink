import ZilberPink.HiggsScalarFiltered
import ZilberPink.PhysicalIndexArithmetic
import ZilberPink.PhysicalIndexSum
import ZilberPink.TransvectionIndex
import ZilberPink.TransvectionIrreducible

/-!
# Arithmetic filtered realizations in rank two on at most three punctures
-/

/-!
## Rank two on at most three punctures

For positive period the underlying vector connection
has an arithmetic realization. The filtration is
handled separately by the degree separation criterion.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneVariation LogDegree PlaneFlag AffineLine
noncomputable section

variable {P : Finset ℂ} {d : Fin 2 → ℤ} {A : ℂ → Mat 2}

theorem positive_two (h : Fitted P A d) (hd : P.card ≤ 2) : Positive P A d := by
  obtain ⟨N,hN,hn⟩ := Infinitesimal.exists_clears h
  refine ⟨N,hN,hn,?_⟩
  rw [cost_eq_sum]
  calc
    _ ≤ ∑ _ : Points P, 2 := Finset.sum_le_sum fun _ _ => Scott.codim_two_le _
    _ < 2*(2*2) := by simpa [Points] using (show (P.card+1)*2 < 2*(2*2) by omega)

theorem arithmetic_rank_two (V : Variation (model P) 2) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hd : P.card ≤ 2)
    (h : 0 < V.data.p (whole (Space P))) : ∃ B, ArithmeticRegular P B ∧ Nonempty (Realization V B) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨F⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  have hn := normalSplit_of_splitting F
  exact arithmetic_connection (Global.realization F.frame) (V.irreducible_two_of_period (smooth P) x h)
    hn hp (positive_two hn.fitted hd)

end
end ZilberPink.Fuchsian.Physical

/-! ## Filtered realizations on the punctured line -/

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
