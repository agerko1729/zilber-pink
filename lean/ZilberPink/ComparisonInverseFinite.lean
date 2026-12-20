import ZilberPink.ComparisonInversePowers
import ZilberPink.AADFinite

/-!
# A finite list of height tests in each rank

All systems tested here have full infinitesimal monodromy.
Their marked loop traces suffice for comparison.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set
noncomputable section

variable (S : ModelObj) (hS : S.M.StableOverAlgebraics) {r : ℕ} (A : Set (Variation S.M r))
include hS

theorem finite_height_tests (ha : ∀ V ∈ A, ∃ z, V.FullMonodromyLie S.smooth z) :
    ∃ L : Finset (Variation S.M r), (↑L : Set (Variation S.M r)) ⊆ A ∧
      (∀ V ∈ A, ∃ W ∈ L, V.EqualLoopTraces W) ∧
      ((∀ V ∈ A, V.HasHeightComparison) ↔ (∀ V ∈ L, V.HasHeightComparison)) ∧
      ((∀ V ∈ A, S.HeightPowers V.asWeighted) ↔ (∀ V ∈ L, S.HeightPowers V.asWeighted)) ∧
      ((∀ V ∈ A, S.ArithmeticJointFinite V.asWeighted) ↔ (∀ V ∈ L, S.ArithmeticJointFinite V.asWeighted)) := by
  obtain ⟨L,hL,hr,hf⟩ := S.finite_joint_tests hS A
  refine ⟨L,hL,hr,⟨fun h V hv => h V (hL hv),?_⟩,⟨fun h V hv => h V (hL hv),?_⟩,hf⟩
  · intro h V hv
    obtain ⟨W,hw,ht⟩ := hr V hv
    obtain ⟨z,hz⟩ := ha V hv
    obtain ⟨F,hF⟩ := W.exists_loopMap_of_trace V z S.smooth (ht.symm z)
    exact hF.heightComparison_of_full hS hz (h W hw)
  intro h V hv
  obtain ⟨W,hw,ht⟩ := hr V hv
  obtain ⟨z,hz⟩ := ha V hv
  exact (h W hw).of_trace hS hz ht.symm

end
end ZilberPink.Coordinates.ModelObj
