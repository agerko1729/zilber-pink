import ZilberPink.ArithmeticBaseIso
import ZilberPink.PointRealizationIso

/-!
# When pointwise matches on varying arithmetic bases give one fixed target
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation

variable {A : ModelObj} (V : WeightedVariation A.M 0)

/-- The target model, rank, variation and matching point may all
depend on the source point. The target has full monodromy Lie algebra. -/
def arithmeticFullMatches : Set A.X :=
  {x | ∃ B : ModelObj, B.M.StableOverAlgebraics ∧ x ∈ V.fullMatchPoints B}

theorem arithmeticFullMatches_eq :
    V.arithmeticFullMatches = ⋃ i, V.fullMatchPoints (ArithmeticBase.obj i) := by
  ext x
  constructor
  · rintro ⟨B,hb,hx⟩
    obtain ⟨i,⟨F⟩⟩ := ArithmeticBase.exists_iso B hb
    exact mem_iUnion.mpr ⟨i,(V.fullMatchPoints_eq_of_iso F) ▸ hx⟩
  intro hx
  obtain ⟨i,h⟩ := mem_iUnion.mp hx
  exact ⟨_,ArithmeticBase.stable i,h⟩

theorem nonmeagre_arithmeticFullMatches_iff : ¬ IsMeagre (A.M.value ⁻¹' V.arithmeticFullMatches) ↔
    ∃ (B : ModelObj) (W : WeightedVariation B.M 0) (z : B.X),
      B.M.StableOverAlgebraics ∧ W.V.FullMonodromyLie B.smooth z ∧ ¬ IsMeagre (A.M.value ⁻¹' V.matchedPoints W) := by
  constructor
  · rw [V.arithmeticFullMatches_eq]
    intro h
    obtain ⟨i,W,z,hW,hm⟩ := V.exists_full_matches ArithmeticBase.obj h
    exact ⟨_,W,z,ArithmeticBase.stable i,hW,hm⟩
  rintro ⟨B,W,z,hb,hW,hm⟩ h
  apply hm
  apply h.mono
  intro x hx
  exact ⟨B,hb,W,z,hW,hx⟩

end WeightedVariation
end
end ZilberPink.Coordinates
