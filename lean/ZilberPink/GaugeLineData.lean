import ZilberPink.GaugeRegularOps

/-!
# Connections, filtration indices and an optional bilinear operation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

/-- In an adapted frame the filtration is constant. The first
matrix is the connection, and the rest encode a bilinear operation.
Setting the latter matrices to zero omits the operation. -/
abbrev Data (r : ℕ) := Option (Fin r) → ℂ → Mat r

variable {r : ℕ} (P : Finset ℂ) (a : Fin r → ℤ) (A B : Data r)

def bracket (z : ℂ) (u v : Vec r) : Vec r := ∑ i, u i • (A (some i) z).mulVec v

def upper (M : Mat r) := ∀ i j, a i < a j → M i j = 0

structure Arrow (F : ℂ → Mat r) : Prop where
  regular : Regular P F
  horizontal : Horizontal P (A none) (B none) F
  filtered : ∀ z ∉ P, upper a (F z)
  preserves : ∀ z ∉ P, ∀ u v, (F z).mulVec (bracket A z u v) =
    bracket B z ((F z).mulVec u) ((F z).mulVec v)

def Iso := ∃ F G, Arrow P a A B F ∧ Arrow P a B A G ∧ ∀ z ∉ P, G z * F z = 1 ∧ F z * G z = 1

def Defined := ∀ i, ArithmeticRegular P (A i)
def RationalInParameter := ∀ i, Regular P (A i)

def act (σ : ArithmeticAut) : Data r := fun i => conjugate σ (A i)

end FilteredLine
end
end ZilberPink.Fuchsian
