import ZilberPink.GaugeLineFamily
import ZilberPink.GaugeEquations

/-!
# Connection and derivative entries as coefficient polynomials
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

open AffineTest
variable {I J : Type} {r n : ℕ} (P : Finset ℂ) (e : I → ℕ)

def term (i : I) (l : ℕ) (z : ℂ) := z ^ l / poles P z ^ e i

theorem family_sum (x : Idx I r n → ℂ) (i : I) (z : ℂ) (j k : Fin r) :
    family P e x i z j k = ∑ l : Fin n, x (i,j,k,l) * term P e i l.val z := by
  simp only [family,term,Finset.sum_div,mul_div_assoc]

def jet (x : Idx I r n → ℂ) (i : I) (z : ℂ) : Mat r :=
  fun j k => ∑ l : Fin n, x (i,j,k,l) * deriv (term P e i l.val) z

theorem family_derivative (x : Idx I r n → ℂ) (i : I) {z : ℂ} (hz : z ∉ P) :
    HasDerivAt (family P e x i) (jet P e x i z) z := by
  have he (l) : DifferentiableAt ℂ (term P e i l) z :=
    ((analyticAt_id.pow l).div ((analyticAt_poles P z).pow _) (pow_ne_zero _ ((poles_ne_zero P z).mpr hz))).differentiableAt
  let L : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun v j k => v (j,k), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h : HasDerivAt (fun t (p : Fin r × Fin r) => family P e x i t p.1 p.2)
      (fun p => jet P e x i z p.1 p.2) z := by
    apply hasDerivAt_pi.mpr
    rintro ⟨j,k⟩
    simp only [family_sum,jet]
    exact HasDerivAt.fun_sum fun l _ => (he l.val).hasDerivAt.const_mul _
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

variable {x : (J → ℂ) → Idx I r n → ℂ} (hx : ∀ l, Expression (fun y => x y l))
include hx

theorem family_expression (i : I) (z : ℂ) (j k : Fin r) :
    Expression (fun y => family P e (x y) i z j k) := by
  simp only [family_sum]
  exact Expression.sum fun l => (hx (i,j,k,l)).mul (Expression.const _)

theorem jet_expression (i : I) (z : ℂ) (j k : Fin r) :
    Expression (fun y => jet P e (x y) i z j k) :=
  Expression.sum fun l => (hx (i,j,k,l)).mul (Expression.const _)

end FilteredLine
end
end ZilberPink.Fuchsian
