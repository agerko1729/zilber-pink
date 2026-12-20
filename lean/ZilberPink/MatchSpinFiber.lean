import ZilberPink.MatchElliptic
import ZilberPink.SpinEllipticList

/-!
# Orbit comparison for sums of split ternary blocks
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open AffineLine
variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

open WeightedVariation Legendre.Factors
variable {U : WeightedVariation A.M 0}

/-- A fiberwise condition independent of any global numbering
or flat lift through the spin group. -/
def SplitFiber (U : WeightedVariation A.M 0) (x : A.X) : Prop :=
  ∃ (k : ℕ) (F : Fin k → Frame) (P : Fin k → MTQuotient U.r 3),
    Splits F P U.V.label (U.V.H x x) ∧ ∀ i, Isotropic (F i).Q

theorem SplitFiber.elliptic {x : A.X} (h : SplitFiber U x) : EllipticFiber U x := by
  obtain ⟨k,F,P,hs,hi⟩ := h
  have hx := U.V.polarized x x (U.V.covers x)
  rw [U.weight] at hx
  obtain ⟨E,u,hu,he⟩ := hs.exists_elliptic hx hi
  obtain ⟨φ,hφ⟩ := he.preferred Joint.mark
  have hr := hφ.self
  refine ⟨base,E,Joint.mark,_,u,hu,φ,E.V.covers _,U.V.covers x,hr.2.2.1,?_⟩
  intro t ht
  change φ _ = torusOperator U.V.weight U.V.label (U.V.H x x) t
  rw [U.weight]
  exact hr.2.2.2 t ht

theorem finite_of_split_fibers (h : ∀ x, SplitFiber U x) (ha : U.V.data.a (whole _) ≤ 2) :
    U.V.FiniteOptima :=
  finite_of_elliptic_fibers (fun x => (h x).elliptic) ha

theorem zilberPink_of_split_fibers (h : ∀ x, SplitFiber U x) (ha : U.V.data.a (whole _) ≤ 2) :
    U.V.PullbackZilberPink (A:=A) :=
  U.V.pullbackZilberPink_iff.mpr (finite_of_split_fibers h ha)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
