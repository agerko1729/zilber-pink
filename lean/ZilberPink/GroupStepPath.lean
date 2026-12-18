import Mathlib.Analysis.Convex.PathConnected
import ZilberPink.ComplexPoints
import ZilberPink.GroupSteps

/-!
# Paths inside one marking

The line segment between two parameters in a ball projects to
a path inside the subvariety in the classical topology.
-/

namespace ZilberPink.Coordinates

open Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace Variation

variable {V : Variation M r} {Y : Subvariety X} {x y : X}

theorem MarkedStep.exists_path (h : V.MarkedStep Y x y) :
    ∃ (i : X) (γ : Path (M.point x) (M.point y)),
      (∀ t, M.value (γ t) ∈ V.patch i ∧ M.value (γ t) ∈ (Y : Set X)) ∧
        V.markedGroup i x ⊆ V.markedGroup i y := by
  obtain ⟨i, d, f, c, ε, hf, hp, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, he⟩ := h
  have hu := (convex_ball c ε).isPathConnected ⟨a, ha⟩
  obtain ⟨γ, hγ⟩ := (hu.joinedIn a ha b hb).map_continuousOn
    (ProjectiveModel.continuousOn_point_of_plots hf)
  refine ⟨i, γ, fun t => ?_, he⟩
  obtain ⟨u, hU, heq⟩ := hγ t
  change M.value (γ t) ∈ V.patch i ∧ M.value (γ t) ∈ (Y : Set X)
  rw [← heq]
  exact hp u hU

end Variation
end ZilberPink.Coordinates
