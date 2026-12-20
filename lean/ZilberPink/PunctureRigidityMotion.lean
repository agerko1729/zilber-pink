import ZilberPink.PunctureRigidityCharacters
import ZilberPink.PunctureRigidityAdjust
import ZilberPink.PunctureAlignScott

/-!
# Criteria for simultaneous alignment of moving puncture systems
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Physical RiemannCover.Inertia Energy.Characters
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {P : Finset ℂ} {x : punctured P} (b : MeridianCircuit x n)
    (V : Variation (model P) r)

open Equations.Filtered
variable {b V}

theorem countableTraces_of_characters (hc : ∀ g, (traceValues b V g).Countable) :
    CountableTraces V x :=
  fun _ _ R hn => (motion_of_countable hc R hn).countable

theorem PhysicallyRigid.motionAligns (h : PhysicallyRigid b V) (hx : IsAlgebraic ℚ x.val) :
    MotionAligns V x :=
  (countableTraces_of_characters (fun g => (h.finite g).countable)).aligns hx

end
end ZilberPink.ScottMotion
