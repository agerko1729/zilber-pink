import ZilberPink.RelativeLawsUnique
import ZilberPink.VolumeLawTriangle
import ZilberPink.VolumeCompletion

/-!
# Distance laws and midpoints on the completion of a shifted lattice
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open UniformSpace Trace.Rectangle

def relative :
    letI := V.metric
    RelativeLaws X := by
  letI := V.metric
  exact ⟨V.law,fun x y => (V.second x y).trans (V.dist_sq x y).symm,
    fun x y s => (V.reverse x y s).trans (V.test y x s).symm,fun x y z s t => by
      rw [V.test,V.test,V.test]
      exact V.F_triangle x y z s t⟩

/-- The extension has the exact second moment, directed triangle
    inequalities and continuous tests. No topology on the laws themselves
    is required to state the result. -/
theorem completed_laws :
    letI := V.metric
    HasMidpoints (Completion X) ∧ ∃! Q : RelativeLaws (Completion X),
      ∀ x y : X, Q.law (x : Completion X) (y : Completion X) = V.law x y := by
  letI := V.metric
  exact ⟨V.completion,V.relative.unique_extension Completion.coe_isometry Completion.denseRange_coe⟩

end Volume

end
end ZilberPink.Transport
