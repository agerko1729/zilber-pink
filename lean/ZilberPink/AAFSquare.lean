import ZilberPink.AAFLoopSpan
import ZilberPink.AAFNormalizer
import ZilberPink.ASHodge

/-!
# The loop span on the square without full monodromy
-/

namespace ZilberPink.Coordinates.Variation

open Set HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

include hs

theorem square_normalizes_span : V.squarePair.genericGroup ⟨z,z⟩ ⊆ normalizer (V.homSpan z) := by
  apply V.squarePair.generic_normalizer_of_loop (M.smooth_segre M hs hs) _ (V.rational_homSpan z)
    (fun _ he => V.square_loop_normalizes z he)
  intro t ht
  change torusOperator V.weight (Fin.append V.label V.label) (block (V.H z z) (V.H z z)) t ∈ _
  have hb := (V.polarized z z (V.covers z)).basis
  rw [torus_block _ _ _ hb hb]
  exact V.diagonal_normalizes_span z (V.torus_normalizes_span z hs ht)

theorem squareSpan_smooth : Nonempty (V.SquareSpan z hs) := by
  have h (e : RationalChange (r+r)) (he : e ∈ V.squarePair.monodromyGroup ⟨z,z⟩) :
      ∀ T ∈ V.homSpan z, e.l * T * e.v ∈ V.homSpan z := by
    rw [← Matrix.inv_eq_right_inv e.lv]
    exact (V.square_loop_normalizes z he).2
  obtain ⟨s,E,he,⟨U⟩⟩ := V.squarePair.exists_matrixSubsystem (M.smooth_segre M hs hs) ⟨z,z⟩
    (V.homSpan z) (V.rational_homSpan z) (fun _ ha => (V.square_normalizes_span hs z ha).2) h
  exact ⟨s, E, he, U⟩

end ZilberPink.Coordinates.Variation
