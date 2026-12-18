import ZilberPink.AnalyticConeChow
import ZilberPink.ProjectiveAnalyticCone

/-!
# Algebraicity on a projective model

The cone over a subset with local analytic equations on
projective charts is analytic off the vertex. Chow's theorem
for cones gives homogeneous equations on projective points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set

variable {X : Type*} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {A : Set X}

theorem ChartAnalyticSet.exists_homogeneous_equations (h : M.ChartAnalyticSet A) (hp : M.Projective) :
    ∃ F : Finset (MvPolynomial (Fin n) ℂ),
      (∀ p ∈ F, p ≠ 0 ∧ ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d) ∧
      A = {x | ∀ p ∈ F, MvPolynomial.eval (M.rep x) p = 0} := by
  obtain ⟨F, hf, he⟩ := (h.analyticCone hp).exists_homogeneous_equations
  refine ⟨F, hf, Set.ext fun x => ?_⟩
  rw [← M.rep_mem_coneOf A x, he]
  rfl

theorem ChartAnalyticSet.isClosed_of_projective (h : M.ChartAnalyticSet A) (hp : M.Projective) :
    IsClosed A :=
  h.isClosed_of_cones hp (fun _ h => h.algebraic)

theorem PlotAnalyticSet.isClosed_of_projective (h : M.PlotAnalyticSet A)
    (hp : M.Projective) (hs : M.SmoothOfDim d) : IsClosed A :=
  (h.local_equations hs).isClosed_of_projective hp

end ZilberPink.Coordinates.ProjectiveModel
