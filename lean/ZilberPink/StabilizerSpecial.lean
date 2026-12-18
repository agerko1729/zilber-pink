import ZilberPink.GenericHodgeVectors
import ZilberPink.PeriodStabilizerCount
import ZilberPink.PointCentralizer
import ZilberPink.SmoothGroupPath

/-!
# Special components of stabilizer count loci

In a common marking, inclusion of point groups gives reverse
inclusion of flag stabilizers. Transport to a maximal point
thus places a lower bound on the order of the stabilizers
throughout each irreducible subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Set PolarizedQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {x y z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

theorem periodStabilizerCount_transport (γ : Path (M.point x) (M.point z)) :
    V.periodStabilizerCount hΓ x = Nat.card (flagStabilizer Γ
      ⟨(V.transportedFrame γ).val, (V.polarized_transportedFrame γ).mem_polarizedFrames⟩) := by
  apply V.periodStabilizerCount_eq
  apply forget_injective Γ
  rw [forget_mk, V.forget_polarizedPeriodMap, M.value_point, V.chosenPeriodMap_eq_class hΓ γ]
  rfl

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) {Y : Subvariety X}
include hQ hI

theorem periodStabilizerCount_le_of_groupPath (h : V.GroupPath Y x y) :
    V.periodStabilizerCount hΓ y ≤ V.periodStabilizerCount hΓ x := by
  obtain ⟨γ, _, hm⟩ := h
  letI := M.pathConnected_points
  let η := PathConnectedSpace.somePath (M.point y) (M.point z)
  let B : polarizedFrames V.weight V.label (V.Q z) :=
    ⟨(V.transportedFrame (γ.trans η)).val, (V.polarized_transportedFrame (γ.trans η)).mem_polarizedFrames⟩
  let C : polarizedFrames V.weight V.label (V.Q z) :=
    ⟨(V.transportedFrame η).val, (V.polarized_transportedFrame η).mem_polarizedFrames⟩
  have hsub : pointGroup V.weight V.label B.val ⊆ pointGroup V.weight V.label C.val := by
    change pointGroup V.weight V.label (V.transportedFrame (γ.trans η)).val ⊆
      pointGroup V.weight V.label (V.transportedFrame η).val
    rw [V.pointGroup_transportedFrame, V.pointGroup_transportedFrame, V.transportChange_trans]
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨_, hm hT, (RationalChange.comp_act _ _ _).symm⟩
  have hs : flagStabilizer Γ C ≤ flagStabilizer Γ B := by
    intro e he
    have hc := (mem_flagStabilizer_iff_commute (C := C) hQ (V.polarized_transportedFrame η)
      (fun _ => rfl) e).mp he
    apply (mem_flagStabilizer_iff_commute (C := B) hQ (V.polarized_transportedFrame (γ.trans η))
      (fun _ => rfl) e).mpr
    exact ⟨hc.1, fun _ hT => hc.2 _ (hsub hT)⟩
  rw [V.periodStabilizerCount_transport hΓ η, V.periodStabilizerCount_transport hΓ (γ.trans η)]
  exact ncard_le_ncard hs (finite_flagStabilizer hQ hI B)

theorem periodStabilizerCount_le_of_max (hs : M.Smooth)
    (hy : y ∈ (Y : Set X)) (hm : V.dimPointLie y = V.data.g Y) (hx : x ∈ (Y : Set X)) :
    V.periodStabilizerCount hΓ y ≤ V.periodStabilizerCount hΓ x :=
  V.periodStabilizerCount_le_of_groupPath hΓ hQ hI (V.groupPath_to_maximal_smooth hs hx hy hm)

/-- Maximal irreducible closed subsets of an upper level are special
even where closedness of the whole level is unavailable. -/
theorem special_periodStabilizerCount (hs : M.Smooth) (l : ℕ) :
    maximalMembers (inside {x | l ≤ V.periodStabilizerCount hΓ x}) ⊆ V.data.special := by
  rintro Z ⟨hz, hmax⟩ Y hlt he
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
  refine hmax Y (fun y hy => ?_) hlt
  exact (hz hx).trans (V.periodStabilizerCount_le_of_max hΓ hQ hI hs (hlt.le hx) (hm.trans he.symm) hy)

end ZilberPink.Coordinates.Variation
