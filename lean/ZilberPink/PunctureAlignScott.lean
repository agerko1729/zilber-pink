import ZilberPink.PunctureAlignPersistent
import ZilberPink.ScottMotionAlignment

/-!
# A centralizer bound gives an arithmetic realization on arbitrarily punctured planes
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open AffineLine RiemannCover.Inertia Physical ScottMotion

/-- A separate countable set suffices for each based loop and each
normalized presentation. -/
def CountableTraces (V : Variation (model P) r) (x : punctured P) :=
  ∀ (A : ℂ → Mat r) (d : Fin r → ℤ) (R : Realization V A) (h : NormalSplit P A d), CountableMotion R h x

theorem CountableTraces.aligns (hc : CountableTraces V x) (hx : IsAlgebraic ℚ x.val) : MotionAligns V x := by
  intro k n l p C A L u d R hn h₀ hL hv hi hp ha he S hS U hU
  exact ScottMotion.align R hn hx h₀ hL hv hi hp ha he (hc _ _ R hn) S hS hU

variable {m : ℕ} (b : MeridianCircuit x m)

theorem countableTraces_scalar (hi : Scott.Irreducible (V.loopMatrices (classicalLine P) x))
    (hr : ∑ i, Scott.codim (V.loopMatrices (classicalLine P) x (b.loop i)) < 2*(r*r)) :
    CountableTraces V x := fun _ _ R h => (scalar_criterion R h b hi hr).countable

variable {z : AffineLine.Space P} (D : V.MonodromySplit (smooth P) z)

theorem countableTraces_group
    (hr : ∑ i, (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i)-1).rank ≤ 2*D.s) :
    CountableTraces D.moving.variation x := fun _ _ R h => (group_criterion b D R h hr).countable

/-- The punctures may be arbitrary complex numbers. The basepoint is
algebraic. The conclusion includes a variation on a total space. -/
theorem realization_of_group (hx : IsAlgebraic ℚ x.val)
    (E : V.MonodromySplit (smooth P) (of x.val x.property))
    (hr : ∑ i, (E.moving.variation.loopMatrices (classicalLine P) x (b.loop i)-1).rank ≤ 2*E.s) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  TubeModel.realization_of_motion hx E ((countableTraces_group b E hr).aligns hx)


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
