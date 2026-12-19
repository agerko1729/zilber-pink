import ZilberPink.AAGSurjectiveCurve
import ZilberPink.AAGCurveBasepoint

/-!
# Monodromy detected on an algebraic curve

Any point of the curve gives a surjection on fundamental
groups. Regular pullback recovers the entire monodromy in
the lattice at its image.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve

open Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (A : M.SurjectiveCurve)

theorem loops_at (y : A.C.M.Points) : Function.Surjective (FundamentalGroup.map A.regular.onPoints y) := by
  haveI := A.C.M.pathConnected_points
  exact PathCover.surjective_change_point _ (PathConnectedSpace.somePath A.w y) A.loops

theorem monodromyGroup (V : Variation M r) (x : A.C.X) :
    (V.pullback A.regular).monodromyGroup x = V.monodromyGroup (A.f x) :=
  V.pullback_monodromyGroup_of_surjective A.regular x (A.loops_at _)

theorem range_piMatrices (V : Variation M r) (u : A.C.M.Points) :
    range ((V.pullback A.regular).piMatrices u) = range (V.piMatrices (A.regular.onPoints u)) := by
  rw [V.piMatrices_pullback]
  change range ((V.piMatrices _) ∘ (FundamentalGroup.map _ _)) = _
  rw [range_comp,(A.loops_at _).range_eq,image_univ]

end ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve
