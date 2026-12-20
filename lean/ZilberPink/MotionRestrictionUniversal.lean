import ZilberPink.MotionRestrictionEquation
import ZilberPink.MotionNormalizedUniversal

/-!
# Descent of the universal trace test from larger configurations
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

/-- A failure persists under deletion of any further ordinary points. -/
theorem OmissionTest.restrict (hq : OmissionTest Q) (h : P ⊆ Q) : OmissionTest P :=
  (omissionTest_iff_all P).mpr fun _ V =>
    (Restriction.omitsDisks_iff h V _ (defaultMark Q)).mp (hq.omits _ _)

theorem all_omissions_iff_cofinal {S : Set (Finset ℂ)} (hS : ∀ P, ∃ Q ∈ S, P ⊆ Q) :
    (∀ P : Finset ℂ, OmissionTest P) ↔ ∀ Q ∈ S, OmissionTest Q := by
  refine ⟨fun h Q _ => h Q,fun h P => ?_⟩
  obtain ⟨Q,hq,hi⟩ := hS P
  exact (h Q hq).restrict hi

end
end ZilberPink.ScottMotion
