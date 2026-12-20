import ZilberPink.GaugeLineExpression
import ZilberPink.GaugeLineIso

/-!
# Closed equations for forward and inverse changes of frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open GaugeDescent
variable {K : Type} {r : ℕ} {P : Finset ℂ} (a : Fin r → ℤ)
    {A B : (K → ℂ) → Data r} {F G F' : (K → ℂ) → ℂ → Mat r}

def MatFamily (F : (K → ℂ) → ℂ → Mat r) := ∀ z, MatExpr (fun x => F x z)
def DataFamily (A : (K → ℂ) → Data r) := ∀ i z, MatExpr (fun x => A x i z)

theorem arrow_closed (ha : DataFamily A) (hb : DataFamily B)
    (hf : MatFamily F) (hg : MatFamily F') (hr : ∀ x, Regular P (F x))
    (hd : ∀ x z, z ∉ P → HasDerivAt (F x) (F' x z) z) :
    ClosedEquations (fun x => Arrow P a (A x) (B x) (F x)) := by
  have h₁ : ClosedEquations (fun x => ∀ z ∉ P, F' x z = B x none z * F x z - F x z * A x none z) :=
    ClosedEquations.all fun z => ClosedEquations.all fun _ =>
      (hg z).eq (((hb none z).mul (hf z)).sub ((hf z).mul (ha none z)))
  have h₂ : ClosedEquations (fun x => ∀ z ∉ P, upper a (F x z)) :=
    ClosedEquations.all fun z => ClosedEquations.all fun _ => (hf z).filtered a
  have h₃ : ClosedEquations (fun x => ∀ z ∉ P, ∀ u v, (F x z).mulVec (bracket (A x) z u v) =
      bracket (B x) z ((F x z).mulVec u) ((F x z).mulVec v)) :=
    ClosedEquations.all fun z => ClosedEquations.all fun _ =>
      ClosedEquations.all fun u => ClosedEquations.all fun v =>
        ((hf z).apply (bracket_expression (fun i => ha i z) (VecExpr.const u) (VecExpr.const v))).eq
          (bracket_expression (fun i => hb i z) ((hf z).apply (VecExpr.const u)) ((hf z).apply (VecExpr.const v)))
  refine (h₁.both (h₂.both h₃)).congr fun x => ⟨?_,?_⟩
  · rintro ⟨h,k,l⟩
    exact ⟨hr x,fun z hz => (h z hz) ▸ hd x z hz,k,l⟩
  exact fun h => ⟨fun z hz => (hd x z hz).unique (h.horizontal z hz),h.filtered,h.preserves⟩

theorem inverse_closed (hf : MatFamily F) (hg : MatFamily G) :
    ClosedEquations (fun x => ∀ z ∉ P, G x z * F x z = 1 ∧ F x z * G x z = 1) :=
  ClosedEquations.all fun z => ClosedEquations.all fun _ =>
    (((hg z).mul (hf z)).eq (MatExpr.const 1)).both (((hf z).mul (hg z)).eq (MatExpr.const 1))

end FilteredLine
end
end ZilberPink.Fuchsian
