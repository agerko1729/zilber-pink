import ZilberPink.PunctureRigidityMotion
import ZilberPink.PunctureRigidityShort

/-!
# Arithmetic isolated data and persistence for rigid systems
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Physical RiemannCover.Inertia Energy.Characters
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {P : Finset ℂ} {x : punctured P} (b : MeridianCircuit x n)
    (V : Variation (model P) r)

open Equations Equations.Filtered GaugeFamily BoundaryFamily RealizedFamily FrameTuple
variable {b V} {S : Set (Path x x)} {l a q : ℕ} {d : Fin r → ℤ} {y : Vec (size d l a q+r*r)}

theorem PhysicallyRigid.algebraic (h : PhysicallyRigid b V) (hx : IsAlgebraic ℚ x.val)
    (hi : IsolatedData (primary d l a q) (polesOf d l a q) x.val y)
    (hp : punctures (polesOf d l a q) (base _ _ y) = P)
    (hd : scalarPart (basis (primary d l a q) (base _ _ y)) = polePolynomial P)
    (hn : NormalSplit P (coeff (primary d l a q) (base _ _ y)) d)
    (R : Realization V (coeff (primary d l a q) (base _ _ y)))
    (hR : ConjugateReturn.initial x R = FrameTuple.matrix _ _ y) :
    ∀ i, IsAlgebraic ℚ (base (size d l a q) r y i) :=
  MotionAligns.algebraic (h.motionAligns hx) hi hp hd hn R hR

theorem PhysicallyRigid.persistent (h : PhysicallyRigid b V) (hx : IsAlgebraic ℚ x.val)
    (hs : S.Finite) (hg : Generates S) {u : Vec q} (hu : Injective u) (he : Finset.univ.image u = P) :
    ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → Carries V x S (Finset.univ.image y) :=
  MotionAligns.persistent (h.motionAligns hx) hx hs hg hu he

theorem motionAligns_of_short (hx : IsAlgebraic ℚ x.val)
    {T : Set (FundamentalGroup (punctured P) x)} (ht : T.Finite) (hg : Submonoid.closure T = ⊤)
    (hc : ∀ g ∈ Energy.tests T (2*r^2), (traceValues b V g).Countable) : MotionAligns V x :=
  (countableTraces_of_characters (countable_of_short ht hg hc)).aligns hx

variable (D : V.MonodromySplit (smooth P) (ClosedFamily.mark x))

theorem realization_of_rigidity (hx : IsAlgebraic ℚ x.val) (h : PhysicallyRigid b D.moving.variation) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  TubeModel.realization_of_motion hx D (h.motionAligns hx)

end
end ZilberPink.ScottMotion
