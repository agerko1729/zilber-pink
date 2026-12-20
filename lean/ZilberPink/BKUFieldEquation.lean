import ZilberPink.BKUFieldRows
import ZilberPink.RegularDerivative
import ZilberPink.CoefficientMotionTangent

/-!
# Covariant rows of a linear differential equation on an arithmetic chart
-/

namespace ZilberPink.Coordinates.CovariantRow

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module
variable {m n r : ℕ}

variable {x : Vec n} (C : Specialization.Chart x m)

def along (i : Fin m) (b : Vec m → ℂ) (t : Vec m) : ℂ :=
  fderiv ℂ b t (Pi.single i 1)

def iterate (b : Vec m → ℂ) : List (Fin m) → Vec m → ℂ
  | [] => b
  | i::l => along i (iterate b l)

theorem along_congr {b e : Vec m → ℂ} (h : b =ᶠ[𝓝 0] e) (i : Fin m) :
    along i b =ᶠ[𝓝 0] along i e :=
  h.eventuallyEq_nhds.mono fun _ he => DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℂ)) _

theorem iterate_congr {b e : Vec m → ℂ} (h : b =ᶠ[𝓝 0] e) (l : List (Fin m)) :
    iterate b l =ᶠ[𝓝 0] iterate e l := by
  induction l with
  | nil => exact h
  | cons i l ih => exact along_congr ih i

theorem speed (i : Fin m) :
    ∃ δ : ArithmeticDerivation, ArithmeticDerivation.evaluate (C.g 0) δ = fderiv ℂ C.g 0 (Pi.single i 1) := by
  change _ ∈ (ArithmeticDerivation.evaluate (C.g 0)).range
  rw [ArithmeticDerivation.range_evaluate,C.center,← C.tangent_range]
  exact ⟨_,rfl⟩

abbrev Regular (b : Vec m → Vec r) := ∀ j, RegularOverAlgebraics C.g (fun t => b t j)

structure Equation (r : ℕ) where
  reg : C.Regular
  A : Vec m → Fin m → Mat r
  coefficients : ∀ i k j, RegularOverAlgebraics C.g (fun t => A t i k j)

variable {C}

namespace Equation

variable (E : Equation C r)

def frame : Frame m r := ⟨fun i => (speed C i).choose, E.A 0⟩

def Solution (u : Vec m → Vec r) : Prop :=
  AnalyticAt ℂ u 0 ∧ ∀ᶠ t in 𝓝 0, ∀ i j, along i (fun s => u s j) t = ((E.A t i).mulVec (u t)) j

def diff (i : Fin m) (b : Vec m → Vec r) (t : Vec m) : Vec r :=
  (fun j => along i (fun s => b s j) t) + (E.A t i)ᵀ.mulVec (b t)

def word (b : Vec m → Vec r) : List (Fin m) → Vec m → Vec r
  | [] => b
  | i::l => E.diff i (word b l)

variable {b : Vec m → Vec r}

theorem regular_diff (hb : Regular C b) (i : Fin m) : Regular C (E.diff i b) :=
  fun j => (E.reg.partial_of_regular (hb j) i).add
    (RegularOverAlgebraics.sum Finset.univ fun k => (E.coefficients i k j).mul (hb k))

theorem regular_word (hb : Regular C b) (l : List (Fin m)) : Regular C (E.word b l) := by
  induction l with
  | nil => exact hb
  | cons i l ih => exact E.regular_diff ih i

end Equation

end
end ZilberPink.Coordinates.CovariantRow
