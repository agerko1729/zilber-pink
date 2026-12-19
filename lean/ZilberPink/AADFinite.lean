import ZilberPink.AADTests
import ZilberPink.AACAlphabet

/-!
# Finitely many systems for all arithmetic tests at fixed rank
-/

namespace ZilberPink.Coordinates.ModelObj

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) {r : ℕ}

include hB

theorem finite_joint_tests (A : Set (Variation B.M r)) :
    ∃ L : Finset (Variation B.M r), (↑L : Set (Variation B.M r)) ⊆ A ∧
      (∀ V ∈ A, ∃ W ∈ L, V.EqualLoopTraces W) ∧
      ((∀ V ∈ A, B.ArithmeticJointFinite V.asWeighted) ↔ ∀ V ∈ L, B.ArithmeticJointFinite V.asWeighted) := by
  let x := B.M.point (Classical.arbitrary B.X)
  obtain ⟨S,hS,hg⟩ := B.M.finite_alphabet B.smooth x
  exact B.finite_joint_tests_of_alphabet hB x hS hg A

theorem finite_rank_tests (r : ℕ) : ∃ L : Finset (Variation B.M r),
    (∀ V : Variation B.M r, ∃ W ∈ L, V.EqualLoopTraces W) ∧
    ((∀ V : Variation B.M r, B.ArithmeticJointFinite V.asWeighted) ↔
      ∀ V ∈ L, B.ArithmeticJointFinite V.asWeighted) := by
  obtain ⟨L,_,hh,h⟩ := B.finite_joint_tests hB (Set.univ : Set (Variation B.M r))
  exact ⟨L,fun V => hh V (Set.mem_univ V),by simpa using h⟩

end ZilberPink.Coordinates.ModelObj
