import ZilberPink.GOTransport
import ZilberPink.GenericHodgeVectors
import ZilberPink.NFFinite

/-!
# Parallel identification of two polarized fibers

A single path identifying the endpoint filtrations identifies their
point groups and gives the same period class at every common level.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    (V : Variation M r) {x y z : X}

/-- Parallel transport along some path identifies the two filtrations. -/
def SamePeriodAlongPath (x y : X) : Prop :=
  ∃ γ : Path (M.point x) (M.point y), ∀ p,
    step V.label (V.transportedFrame γ).val p = step V.label (V.H y y) p

variable {V}

theorem SamePeriodAlongPath.group_eq (h : V.SamePeriodAlongPath x y) :
    ∃ γ : Path (M.point x) (M.point y),
      (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup y y := by
  obtain ⟨γ, he⟩ := h
  refine ⟨γ, ?_⟩
  rw [← V.pointGroup_transportedFrame]
  exact pointGroup_eq_of_pieces_eq _ _ _ _ _
    ((V.polarized_transportedFrame γ).piece_eq_of_step_eq (V.polarized y y (V.covers y)) he)

theorem SamePeriodAlongPath.dim_eq (h : V.SamePeriodAlongPath x y) :
    V.dimPointLie x = V.dimPointLie y := by
  obtain ⟨γ, he⟩ := h.group_eq
  exact ((V.transportChange γ).image_eq_iff_finrank_eq (V.markedGroup_rational (V.covers x))
    (V.polarized y y (V.covers y)).basis he.le).mp he

theorem SamePeriodAlongPath.chosen_eq [IrreducibleSpace X] (h : V.SamePeriodAlongPath x y)
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) :
    V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y := by
  letI := M.pathConnected_points
  obtain ⟨γ, he⟩ := h
  let δ := PathConnectedSpace.somePath (M.point y) (M.point z)
  rw [V.chosenPeriodMap_eq_class hΓ (γ.trans δ), V.chosenPeriodMap_eq_class hΓ δ, flagClass_eq_iff]
  refine ⟨1, Γ.one_mem, fun p => ?_⟩
  rw [RationalChange.one_l, show (1 : Mat r).mulVec = id from funext Matrix.one_mulVec, image_id,
    V.step_transportedFrame (γ.trans δ), V.transportChange_trans,
    RationalChange.comp_image, ← V.step_transportedFrame γ, he, ← V.step_transportedFrame δ]

variable (V) {f : T → X} (hf : N.RegularInCharts M f)

theorem samePeriodAlongPath_of_pullback {u v : T} (h : (V.pullback hf).SamePeriodAlongPath u v) :
    V.SamePeriodAlongPath (f u) (f v) := by
  obtain ⟨γ, he⟩ := h
  rw [V.pullback_transportedFrame hf γ] at he
  exact ⟨hf.onPath γ, he⟩

theorem samePeriodAlongPath_of_period_zero [IrreducibleSpace X] (hs : M.Smooth)
    (hp : V.data.p (whole X) = 0) (x y : X) : V.SamePeriodAlongPath x y := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point y)
  exact ⟨γ, V.step_transported_eq_of_period_zero hs hp γ⟩

end ZilberPink.Coordinates.Variation
