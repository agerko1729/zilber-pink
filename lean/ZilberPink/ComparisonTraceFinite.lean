import ZilberPink.ComparisonTracePowers
import ZilberPink.AADFinite

/-!
# Finite character tests with separate height and jet witnesses

The height and jet estimates need not be proved on the same
variation. One may also change the weight when selecting a
system with the given loop character.
-/

namespace ZilberPink.Coordinates.ModelObj

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) {r : ℕ}

include hB

theorem finite_moving_height_tests (A : Set (Variation B.M r)) :
    ∃ S : Finset (Variation B.M r), (↑S : Set (Variation B.M r)) ⊆ A ∧
      ∀ W ∈ A, ∃ V ∈ S, ∀ (z : B.X) (E : W.MonodromySplit B.smooth z) (D : ModelObj) (k : ℕ),
        (D.joint B V.asWeighted k).V.HasHeightComparison →
          (D.joint B E.moving.weighted k).V.HasIntrinsicEstimate Set.univ := by
  obtain ⟨S,hS,he,_⟩ := B.finite_joint_tests hB A
  refine ⟨S,hS,fun W hW => ?_⟩
  obtain ⟨V,hV,h⟩ := he W hW
  exact ⟨V,hV,fun z E D k hv => D.moving_intrinsicEstimate_of_traces B V.asWeighted W.asWeighted E h.symm k hv _⟩

theorem finite_split_comparison_tests (A : Set (Variation B.M r)) :
    ∃ S : Finset (Variation B.M r), (↑S : Set (Variation B.M r)) ⊆ A ∧
      ((∀ W ∈ S, ∃ (t : ℕ) (V : Variation B.M t), V.EqualLoopTraces W ∧
        ∀ k, (origin.joint B V.asWeighted k).V.HasHeightComparison) →
      (∀ W ∈ S, ∃ (u : ℕ) (T : Variation B.M u) (z : B.X) (E : T.MonodromySplit B.smooth z),
        W.EqualLoopTraces T ∧ ∀ k, let P := origin.power B k
          let U := (origin.joint B E.moving.weighted k).V
          ∀ C, Chow.DefinedOverAlgebraics P.M.chow C → U.HasDropJetPatches C ∧ P.OptimalBoundaryComparison U C) →
      ∀ W ∈ A, B.ArithmeticJointFinite W.asWeighted) := by
  obtain ⟨S,hS,_,he⟩ := B.finite_joint_tests hB A
  refine ⟨S,hS,fun hv ht => he.mpr (fun W hW => ?_)⟩
  obtain ⟨_,V,he,hv⟩ := hv W hW
  obtain ⟨_,T,z,E,hT,ht⟩ := ht W hW
  have h : V.EqualLoopTraces T := fun x γ => (he x γ).trans (hT x γ)
  obtain ⟨F,hF⟩ := V.exists_loopMap_of_trace T z B.smooth (h z)
  have hf := B.arithmeticJointFinite_of_loopMap_and_moving_jets V.asWeighted T.asWeighted E hB hF hv ht
  exact (B.arithmeticJointFinite_iff_of_equalLoopTraces hB W.asWeighted T.asWeighted hT).mpr hf

end ZilberPink.Coordinates.ModelObj
