import ZilberPink.PureVariations.Holomorphic

/-!
# Realizing a variation in a marked atlas

`ZilberPink.PureVariations.FlatCoordinates` defines the filtered
lattice and `IsVariation`. On a smooth irreducible model we can
choose compatible markings and a common list of Hodge indices.
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
variable [IrreducibleSpace X] (hs : M.Smooth) (D : FilteredLattice (modelSpace M))

include hs in
/-- Existence of a presentation without changing the sheaf or any filtration step. -/
theorem isVariation_iff : IsVariation D ↔ ∃ (r : ℕ) (E : StalkVariation M r), unmark E = D := by
  constructor
  · intro h
    letI : PathConnectedSpace (modelSpace M).space := M.pathConnected_points
    obtain ⟨r, hr⟩ := h.exists_rank
    obtain ⟨b, hb, hp⟩ := h.polarizable
    obtain ⟨e, Q, hQ⟩ := hb.frames hr
    let q := Q ∘ M.point
    have ht (i x : X) (hi : M.point x ∈ e.U (M.point i)) :
        ∃ (a : Fin r → ℤ) (A : Mat r), Polarized D.weight a (q i) A ∧
          ∀ p, step a A p = e.chartStep D.F (M.point i) (M.point x) p := by
      have k := (polarizes_iff _ _ (hQ _ _ hi) (D.F (M.point x)) D.weight).mp (hp (M.point x))
      obtain ⟨a, A, hA, hf⟩ := k.exists_frame
      exact ⟨a, A, hA, fun p => (hf p).trans (e.chartStep_eq D.F hi p).symm⟩
    have hh (x : X) : ∃ (d : ℕ) (P : M.LocalPlot univ x d),
        HorizontalSteps (fun t => e.chartStep D.F (M.point x) (M.point (P.g t))) := by
      obtain ⟨P⟩ := hs.2.exists_local_plot x
      have hi : M.point (P.g 0) ∈ e.U (M.point x) := by rw [P.center]; exact e.covers _
      exact ⟨_, P, h.horizontal (e.marking _) (g := M.point ∘ P.g) P.plot hi⟩
    obtain ⟨a, ha⟩ := exists_common_label hs D.lattice e D.F D.weight q ht hh
    let E : StalkVariation M r :=
      { lattice := D.lattice, frames := e, weight := D.weight, label := a, F := D.F
        form := fun x v u => b x v u, Q := q
        flat := fun i x hi v u => (matrixForm_apply _ _ _).symm.trans (hQ _ _ hi v u)
        pure := ha, horizontal := hh }
    exact ⟨r, E, rfl⟩
  rintro ⟨r, E, rfl⟩
  exact unmark_variation E

end
end ZilberPink.Coordinates.PureVariations
