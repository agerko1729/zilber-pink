import ZilberPink.AAIMarking
import ZilberPink.AAISlot

/-!
# The marked sheet along the upper space

Its local index is taken in the chart centered at the
projection of the point. The indices at nearby points
are related by the transition permutation.
-/

namespace ZilberPink.Coordinates.DirectImage.Charts

open Set Function Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

variable (C : Charts h q) (V : Variation M r)

def mark (x : X) : Fin q :=
  ((C.charts (N.point (f x))).order (N.point (f x))).symm ⟨M.point x,rfl⟩

@[simp] theorem center_mark (x : X) : C.center (f x) (C.mark x) = x := by
  simp only [center, branch, sheet, mark, Equiv.apply_symm_apply, ProjectiveModel.value_point]

theorem branch_near (x : X) : M.Near x (fun y => C.branch (f x) (C.mark x) (f y) = y) := by
  have he : C.sheet (f x) (C.mark x) (h.onPoints (M.point x)) = M.point x :=
    congrArg M.point (C.center_mark x)
  have hc : ContinuousAt (C.sheet (f x) (C.mark x) ∘ h.onPoints) (M.point x) :=
    (C.continuousAt_sheet (C.charts (N.point (f x))).mem (C.mark x)).comp_of_eq
      (h.onPoints.continuous.continuousAt (x := M.point x)) rfl
  have hu := C.same_lift hc continuousAt_id he (fun z => congrArg N.point
    (C.proj (f x) (C.mark x) (f (M.value z))))
  exact (M.eventually_point_iff x _).mp hu

theorem insert_change {x y : X} (he : C.branch (f x) (C.mark x) (f y) = y) :
    insertAt (r := r) (K := ℂ) (C.mark x) * (V.change x y y).map (Int.castRingHom ℂ) =
      (C.change V (f x) (f y) (f y)).map (Int.castRingHom ℂ) * insertAt (r := r) (K := ℂ) (C.mark y) := by
  have hs : C.perm (f x) (f y) (f y) (C.mark x) = C.mark y :=
    C.injective (f y) (f y) ((C.shift _ _ _ _).trans (he.trans (C.center_mark y).symm))
  have ha : C.entry V (f x) (f y) (f y) (C.mark x) = V.change x y y := by
    rw [entry, hs, center_mark, center_mark, he]
  rw [change, blocks_map, ← ha, ← hs]
  exact insert_blocks (C.perm (f x) (f y) (f y))
    (fun a => (C.entry V (f x) (f y) (f y) a).map (Int.castRingHom ℂ)) (C.mark x)

end ZilberPink.Coordinates.DirectImage.Charts
