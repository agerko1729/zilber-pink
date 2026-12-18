import ZilberPink.ClassAlgebraicity
import ZilberPink.Compactification
import ZilberPink.CompactProjective
import ZilberPink.ProjectiveAnalytic
import ZilberPink.SmoothSpecial

/-!
# Algebraicity of bounded Hodge-class images on projective bases

The coefficient bound and local equations work on any smooth
model. On a projective one, Chow's theorem applied to the cone
over each invariant selection proves Zariski closedness.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m d r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} (V : Variation M r)

theorem boundedComponents_of_projective (hw : V.weight = 0)
    (hs : M.SmoothOfDim d) (hp : M.Projective) : V.HasBoundedComponents := by
  apply (V.boundedComponents_iff_closedClassImages hw hs).mpr
  intro K S he
  exact ProjectiveModel.PlotAnalyticSet.isClosed_of_projective
    (fun hf => V.analytic_class_image hw S he hf) hp hs

theorem boundedComponents_of_compact (hw : V.weight = 0)
    (hs : M.SmoothOfDim d) (hk : M.ClassicallyCompact) : V.HasBoundedComponents :=
  V.boundedComponents_of_projective hw hs hk.projective

theorem closedTensorOrbits_of_projective (hs : M.SmoothOfDim d) (hp : M.Projective) :
    V.ClosedTensorOrbits :=
  V.closedTensorOrbits_of_boundedComponents
    (fun m k => (V.tensorVariation m k).boundedComponents_of_projective rfl hs hp)

theorem closedTransported_of_projective (hs : M.SmoothOfDim d) (hp : M.Projective) :
    V.ClosedTransported :=
  V.closedTransported_of_tensorOrbits (V.closedTensorOrbits_of_projective hs hp)

/-- A compatible extension need only match the point groups up
to integral isometry. The source need not be compact. -/
theorem closedTransported_of_projective_pullback (W : Variation N r)
    {f : X → Y} (hf : Continuous f) (h : V.PointwiseCompatible W f)
    (hs : N.SmoothOfDim d) (hp : N.Projective) : V.ClosedTransported :=
  V.closedTransported_of_pullback W hf h (W.closedTransported_of_projective hs hp)

variable [IrreducibleSpace X]

theorem countable_special_of_projective (hs : M.Smooth) (hp : M.Projective) :
    V.data.special.Countable :=
  V.countable_special_smooth hs (V.closedTransported_of_projective hs.2 hp)

theorem countable_optima_of_projective (hs : M.Smooth) (hp : M.Projective)
    {A : Set X} (hA : IsClosed A) : (optima V.data.e (inside A)).Countable :=
  V.countable_optima_smooth hs (V.closedTransported_of_projective hs.2 hp) hA

/-- Equivalence for each test input. Existence of the bound for
general variations remains open. -/
theorem conclusion_iff_of_projective (hs : M.Smooth) (hp : M.Projective) (A : Set X) :
    LocusConclusion V.data A ↔ V.BoundedMaxima A :=
  V.conclusion_iff_boundedMaxima_of_weight_zero hs
    (fun _ W hw => W.boundedComponents_of_projective hw hs.2 hp) A

end ZilberPink.Coordinates.Variation
