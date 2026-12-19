import ZilberPink.AADArithmetic
import ZilberPink.ZTFinite

/-!
# Reducing a family on one stable model to finitely many variations

The finite family can be chosen inside any prescribed set
of rank-r variations. The arithmetic tests on each chosen
member still range over all external powers and all inputs.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

def Variation.asWeighted (V : Variation M r) : WeightedVariation M V.weight := ⟨r,V,rfl⟩

namespace ModelObj

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics)

include hB in
theorem finite_joint_tests_of_alphabet (x : B.M.Points) {S : Set (FundamentalGroup B.M.Points x)}
    (hS : S.Finite) (hg : Submonoid.closure S = ⊤) (A : Set (Variation B.M r)) :
    ∃ L : Finset (Variation B.M r), (↑L : Set (Variation B.M r)) ⊆ A ∧
      (∀ V ∈ A, ∃ W ∈ L, V.EqualLoopTraces W) ∧
      ((∀ V ∈ A, B.ArithmeticJointFinite V.asWeighted) ↔ ∀ V ∈ L, B.ArithmeticJointFinite V.asWeighted) := by
  let e := Homeomorph.refl B.M.Points
  obtain ⟨L,hL,h⟩ := TraceBound.finite_representatives B.smooth e x r hS hg A
  refine ⟨L,hL,?_,fun h V hV => h V (hL hV),fun ht V hV => ?_⟩
  · intro V hV
    obtain ⟨W,hW,he⟩ := h V hV
    exact ⟨W,hW,V.equalLoopTraces_of_pointed W e x he⟩
  obtain ⟨W,hW,he⟩ := h V hV
  exact (B.arithmeticJointFinite_iff_of_pointedCharacter hB V.asWeighted W.asWeighted e x he).mpr (ht W hW)

end ModelObj
end ZilberPink.Coordinates
