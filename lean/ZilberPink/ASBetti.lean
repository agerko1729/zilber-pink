import ZilberPink.ASCarry
import ZilberPink.ASNhood
import ZilberPink.ASSimple

/-!
# The Betti part of the square construction

The integral variation, simple constituents without
repetition, cyclic integral Hodge vector and diagonal
embedding are constructed here. An arithmetic or
filtered de Rham realization is not part of the result.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.MonodromySplit hs z)
    (B : D.moving.variation.SquareSpan z hs)

theorem square_subobject : B.diagonal.LocalHodgeSubobject D.moving.variation := by
  refine B.diagonal.subobject_of_transported D.moving.variation rfl hs z (D.diagonalMatrix B)
    ?_ (D.diagonalMatrix_injective B) ?_
  · obtain ⟨P, he⟩ := D.diagonalMatrix_integral B
    intro σ
    rw [← he]
    ext i j
    exact map_intCast σ (P i j)
  exact fun _ γ _ ht => (D.diagonalMatrix_transported_torus B γ ht).symm

theorem exists_betti_square :
    ∃ B : D.moving.variation.SquareSpan z hs,
      let y : M.Product M := ⟨z, z⟩
      let W := B.sub.variation
      W.weight = 0 ∧ MultiplicityFree (matrixRep (W.monodromyMatrices y)) ∧
      (∃ v : Fin B.s → ℤ, (fun j => (v j : ℂ)) = B.seed) ∧
      (∀ t : ℂ, t ≠ 0 → (torusOperator 0 W.label (W.H y y) t).mulVec B.seed = B.seed) ∧
      Submodule.span ℂ (range fun γ : Path ((M.segre M).point y) ((M.segre M).point y) =>
        (W.transportChange γ).l.mulVec B.seed) = ⊤ ∧
      B.diagonal.LocalHodgeSubobject D.moving.variation := by
  obtain ⟨B⟩ := D.moving.variation.exists_squareSpan z hs D.fullLie
  exact ⟨B, rfl, B.multiplicityFree, B.seed_integral, fun _ ht => B.seed_hodge ht, B.seed_cyclic, D.square_subobject B⟩

end ZilberPink.Coordinates.Variation.MonodromySplit
