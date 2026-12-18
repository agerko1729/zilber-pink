import ZilberPink.AnalyticConeChow
import ZilberPink.ClassAlgebraicity
import ZilberPink.CompactProjective
import ZilberPink.ConeBoundary

/-!
# A boundary criterion for algebraicity

For an analytic locus on a locally closed projective model,
Zariski closedness is equivalent to having local analytic
equations after adjoining the omitted cone, at the boundary
points approached by the locus. Compact loci have no such
boundary points. For bounded Hodge classes the criterion
applies to every selection invariant under class steps.
-/

namespace ZilberPink.Coordinates

open Set

namespace ProjectiveModel

variable {X : Type*} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {A : Set X}

/-- The criterion holds for any presentation, with no smoothness
assumption when local chart equations are supplied. -/
theorem ChartAnalyticSet.isClosed_iff_boundary (hA : M.ChartAnalyticSet A) (P : M.ConePresentation) :
    IsClosed A ↔ P.BoundaryEquations A := by
  refine ⟨fun h v hv => P.zerosAt_of_isClosed h hv.1.2, fun hb => ?_⟩
  exact (M.closed_iff A).mpr ⟨P.filled A, (P.analyticCone_filled hA hb).algebraic,
    Set.ext fun x => (P.rep_mem_filled A x).symm⟩

theorem PlotAnalyticSet.isClosed_iff_boundary (hA : M.PlotAnalyticSet A) (hs : M.SmoothOfDim d)
    (P : M.ConePresentation) : IsClosed A ↔ P.BoundaryEquations A :=
  (hA.local_equations hs).isClosed_iff_boundary P

theorem ChartAnalyticSet.isClosed_of_avoids_boundary (hA : M.ChartAnalyticSet A) (P : M.ConePresentation)
    (hb : Disjoint P.boundary (closure (M.coneOf A))) : IsClosed A :=
  (hA.isClosed_iff_boundary P).mpr fun _ hv => (disjoint_left.mp hb hv.1 hv.2).elim

theorem ConePresentation.disjoint_boundary (P : M.ConePresentation) (A : Set X) :
    Disjoint P.boundary (M.coneOf A) :=
  disjoint_left.mpr fun _ hv h => (P.cone_subset h hv.2).2 hv.1.2

variable {Y : Type} [TopologicalSpace Y] {N : ProjectiveModel Y n} {B : Set Y}

/-- Compactness is required only of the locus in the classical topology. -/
theorem ChartAnalyticSet.isClosed_of_isCompact (hB : N.ChartAnalyticSet B)
    (hk : IsCompact (N.value ⁻¹' B)) : IsClosed B := by
  obtain ⟨P⟩ := (inferInstance : Nonempty N.ConePresentation)
  apply hB.isClosed_of_avoids_boundary P
  rw [(isClosed_coneOf_of_compact hk).closure_eq]
  exact P.disjoint_boundary B

theorem PlotAnalyticSet.isClosed_of_isCompact (hB : N.PlotAnalyticSet B) (hs : N.SmoothOfDim d)
    (hk : IsCompact (N.value ⁻¹' B)) : IsClosed B :=
  (hB.local_equations hs).isClosed_of_isCompact hk

end ProjectiveModel

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- The remaining algebraicity condition for bounded classes
is local at the boundary, including for infinite selections. -/
theorem boundedComponents_iff_boundary (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (P : M.ConePresentation) :
    V.HasBoundedComponents ↔ ∀ (K : ℕ) (S : Set (V.BoundedClass K)),
      (∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S) → P.BoundaryEquations (BoundedClass.x '' S) := by
  rw [V.boundedComponents_iff_closedClassImages hw hs]
  exact forall_congr' fun K => forall_congr' fun S => forall_congr' fun he =>
    ProjectiveModel.PlotAnalyticSet.isClosed_iff_boundary (V.analytic_class_image hw S he) hs P

/-- The criterion also applies directly to transported point groups. -/
theorem closedTransported_iff_boundary (hs : M.SmoothOfDim d) (P : M.ConePresentation) :
    V.ClosedTransported ↔ ∀ i x, x ∈ V.patch i →
      P.BoundaryEquations (V.transported i (V.markedGroup i x)) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hx =>
    ProjectiveModel.PlotAnalyticSet.isClosed_iff_boundary (V.analytic_transported hx) hs P

end Variation
end ZilberPink.Coordinates
