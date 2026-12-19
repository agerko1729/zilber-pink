import ZilberPink.ACLFlag

/-!
# Group dimension is constant on a period fiber

A rational change identifying the flags identifies the
Mumford–Tate groups by conjugation.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z x y : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ)

private theorem group_le_chosen (h : V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y) :
    V.dimPointLie x ≤ V.dimPointLie y := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let δ := PathConnectedSpace.somePath (M.point y) (M.point z)
  rw [V.chosenPeriodMap_eq_class hΓ γ,V.chosenPeriodMap_eq_class hΓ δ,flagClass_eq_iff] at h
  obtain ⟨e,_,he⟩ := h
  let f := (V.transportChange δ).reverse.comp (e.comp (V.transportChange γ))
  have hs (p) : f.l.mulVec '' step V.label (V.H x x) p = step V.label (V.H y y) p := by
    unfold f
    rw [RationalChange.comp_image,RationalChange.comp_image,← V.step_transportedFrame γ,← he]
    exact (V.transportChange δ).reverse_image (V.step_transportedFrame δ p).symm
  have hp := f.piece_image_of_step (V.polarized x x (V.covers x)) (V.polarized y y (V.covers y)) hs
  have hg : f.act '' V.markedGroup x x = V.markedGroup y y := f.pointGroup_eq hp
  unfold dimPointLie pointLieSpace
  rw [← groupRank_eq_finrank,← groupRank_eq_finrank]
  exact maxRank_mono (fun _ hk => f.independentMod_map (f.maps_lie (image_subset_iff.mp hg.le))
    (by rintro _ rfl; simp [RationalChange.act]) hk)

theorem dimPointLie_eq_of_chosen (h : V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y) :
    V.dimPointLie x = V.dimPointLie y :=
  le_antisymm (group_le_chosen V hΓ h) (group_le_chosen V hΓ h.symm)

end ZilberPink.Coordinates.Variation
