import ZilberPink.AXMultiplicity
import ZilberPink.MLSmooth

/-!
# Multiplicity freeness from the loop matrices

For an integral variation on a smooth irreducible base,
the complex representation is semisimple. It suffices
to test commutativity of its commutant on the actual
transports around loops.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

include hs in
theorem multiplicityFree_monodromy
    (h : ∀ A B : Mat r,
      (∀ γ : Path (M.point z) (M.point z), Commute A (V.transportChange γ).l) →
      (∀ γ : Path (M.point z) (M.point z), Commute B (V.transportChange γ).l) → Commute A B) :
    Arithmetic.MultiplicityFree (Arithmetic.matrixRep (V.monodromyMatrices z)) := by
  haveI := V.semisimple_monodromy hs z
  apply Arithmetic.matrix_multiplicityFree_of_commutant
  intro A B ha hb
  exact h A B (fun γ => ha ⟨_, γ, rfl⟩) (fun γ => hb ⟨_, γ, rfl⟩)

end ZilberPink.Coordinates.Variation
