import ZilberPink.AAJMoving
import ZilberPink.AADFinite

/-!
# A finite family of weight-zero systems with full monodromy Lie algebra

For every rank and any family of variations at that rank,
the tests below use the moving summands of representatives
in the family. There is no bound on the orders of the
external powers used in each arithmetic condition.
-/

namespace ZilberPink.Coordinates.ModelObj

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) (z : B.X) {r : ℕ}

include hB

theorem finite_moving_tests (A : Set (Variation B.M r)) :
    ∃ K : Finset (WeightedVariation B.M 0),
      (∀ W ∈ K, W.r ≤ r * r ∧ W.V.FullMonodromyLie B.smooth z ∧
        ∃ V ∈ A, ∃ D : V.MonodromySplit B.smooth z, D.moving.weighted = W) ∧
      (∀ V ∈ A, ∃ U ∈ A, V.EqualLoopTraces U ∧
        ∃ D : U.MonodromySplit B.smooth z, D.moving.weighted ∈ K) ∧
      ((∀ V ∈ A, B.ArithmeticJointFinite V.asWeighted) ↔ ∀ W ∈ K, B.ArithmeticJointFinite W) := by
  classical
  obtain ⟨L,hL,hr,hf⟩ := B.finite_joint_tests hB A
  let D := fun V : Variation B.M r => Classical.choice (V.exists_monodromySplit_smooth B.smooth z)
  let T := fun V => (D V).moving.weighted
  refine ⟨L.image T,?_,?_,hf.trans ?_⟩
  · intro W hW
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hW
    exact ⟨B.moving_rank_le V.asWeighted (D V),(D V).fullLie,V,hL hV,D V,rfl⟩
  · intro V hV
    obtain ⟨U,hU,hu⟩ := hr V hV
    exact ⟨U,hL hU,hu,D U,Finset.mem_image.mpr ⟨U,hU,rfl⟩⟩
  constructor
  · intro h W hW
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hW
    exact (B.arithmeticJointFinite_iff_moving hB V.asWeighted (D V)).mp (h V hV)
  · intro h V hV
    exact (B.arithmeticJointFinite_iff_moving hB V.asWeighted (D V)).mpr (h _ (Finset.mem_image.mpr ⟨V,hV,rfl⟩))

end ZilberPink.Coordinates.ModelObj
