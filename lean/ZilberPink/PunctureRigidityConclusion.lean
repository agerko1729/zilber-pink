import ZilberPink.PunctureRigidityCharacters
import ZilberPink.PunctureRigidityAdjust
import ZilberPink.PunctureAlignScott
import ZilberPink.YFBounded

/-!
# Arithmetic isolated data and persistence for rigid systems
-/

/-!
## Criteria for simultaneous alignment of moving puncture systems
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

/-!
## A finite list of character readings for the peripheral condition
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Physical RiemannCover.Inertia Energy.Characters
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {P : Finset ℂ} {x : punctured P} (b : MeridianCircuit x n)
    (V : Variation (model P) r)

variable {b V} {S : Set (FundamentalGroup (punctured P) x)}

/-- Countability need only be tested on words of length at most twice the
square of the rank, in any finite alphabet generating the group as a monoid. -/
theorem countable_of_short (hs : S.Finite) (hg : Submonoid.closure S = ⊤)
    (ht : ∀ g ∈ Energy.tests S (2*r^2), (traceValues b V g).Countable)
    (g : FundamentalGroup (punctured P) x) : (traceValues b V g).Countable := by
  let D := Energy.tests S (2*r^2)
  letI : Finite D := (Energy.finite_tests hs _).to_subtype
  let f := fun (ρ : FundamentalGroup (punctured P) x →* Mat r) (u : D) => (ρ u.val).trace
  have he (ρ τ : FundamentalGroup (punctured P) x →* Mat r) (h : f ρ = f τ) :
      (ρ g).trace = (τ g).trace :=
    Energy.trace_eq_of_short ρ τ hg (fun w hw hl => congrFun h ⟨_,w,hw,hl,rfl⟩) g
  have hc : (f '' peripheralClass b V).Countable := by
    refine (countable_univ_pi fun u : D => ht u.val u.property).mono ?_
    rintro _ ⟨ρ,hρ,rfl⟩ u _
    exact ⟨ρ,hρ,rfl⟩
  letI : Countable (f '' peripheralClass b V) := hc.to_subtype
  choose T hT hT' using (show ∀ u : f '' peripheralClass b V, ∃ ρ ∈ peripheralClass b V, f ρ = u.val from
    fun u => u.property)
  refine (countable_range (fun u => (T u g).trace)).mono ?_
  rintro _ ⟨ρ,hρ,rfl⟩
  let u : f '' peripheralClass b V := ⟨f ρ,ρ,hρ,rfl⟩
  exact ⟨u,he _ _ (hT' u)⟩

end
end ZilberPink.ScottMotion

/-! ## Arithmeticity and persistence -/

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
