import ZilberPink.GaugeLineJet
import ZilberPink.GaugeClosed

/-!
# Polynomial equalities for matrix and bracket operations
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open AffineTest GaugeDescent
variable {K : Type} {r : ℕ} {v w : (K → ℂ) → Vec r} {f g : (K → ℂ) → Mat r}

def MatExpr (u : (K → ℂ) → Mat r) := ∀ i j, Expression (fun x => u x i j)
def VecExpr (u : (K → ℂ) → Vec r) := ∀ i, Expression (fun x => u x i)

theorem MatExpr.const (M : Mat r) : MatExpr (fun _ : K → ℂ => M) := fun _ _ => Expression.const _

theorem VecExpr.const (u : Vec r) : VecExpr (fun _ : K → ℂ => u) := fun _ => Expression.const _

theorem MatExpr.mul (hf : MatExpr f) (hg : MatExpr g) : MatExpr (fun x => f x * g x) :=
  fun i j => Expression.sum fun l => (hf i l).mul (hg l j)

theorem MatExpr.sub (hf : MatExpr f) (hg : MatExpr g) : MatExpr (fun x => f x - g x) :=
  fun i j => (hf i j).sub (hg i j)

theorem MatExpr.apply (hf : MatExpr f) (hv : VecExpr v) : VecExpr (fun x => (f x).mulVec (v x)) :=
  fun i => Expression.sum fun l => (hf i l).mul (hv l)

theorem MatExpr.eq (hf : MatExpr f) (hg : MatExpr g) : ClosedEquations (fun x => f x = g x) := by
  have h := ClosedEquations.all fun i => ClosedEquations.all fun j => ClosedEquations.eq (hf i j) (hg i j)
  exact h.congr fun _ => ⟨Matrix.ext,fun he _ _ => by rw [he]⟩

theorem VecExpr.eq (hv : VecExpr v) (hw : VecExpr w) : ClosedEquations (fun x => v x = w x) := by
  have h := ClosedEquations.all fun i => ClosedEquations.eq (hv i) (hw i)
  exact h.congr fun _ => ⟨funext,congrFun⟩

theorem MatExpr.filtered (hf : MatExpr f) (a : Fin r → ℤ) : ClosedEquations (fun x => upper a (f x)) :=
  ClosedEquations.all fun i => ClosedEquations.all fun j => ClosedEquations.all fun _ =>
    ClosedEquations.eq (hf i j) (Expression.const 0)

theorem bracket_expression {A : (K → ℂ) → Data r} {z : ℂ}
    (h : ∀ i, MatExpr (fun x => A x i z)) (hv : VecExpr v) (hw : VecExpr w) :
    VecExpr (fun x => bracket (A x) z (v x) (w x)) := by
  intro j
  simp only [bracket,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Expression.sum fun i => (hv i).mul ((h (some i)).apply hw j)

end FilteredLine
end
end ZilberPink.Fuchsian
