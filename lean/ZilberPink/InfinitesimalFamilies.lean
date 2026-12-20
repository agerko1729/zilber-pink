import ZilberPink.InfinitesimalDegrees
import ZilberPink.FirstMonodromyMixed

/-!
# Analytic variation of coefficient vectors on a fixed splitting chart
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Family

open PlaneFlag
variable {P : Finset ℂ} {l : ℕ} {d : Fin r → ℤ} {m : ℤ} {a x : ℂ}

abbrev Scalar (l : ℕ) := Fin l → ℂ
def poly (v : Scalar l) := ∑ i, Polynomial.monomial i.val (v i)
def speed {I : Type} (u : ℂ → I → ℂ) (a : ℂ) (i : I) := deriv (fun t => u t i) a
def RegularAt {I : Type} (u : ℂ → I → ℂ) (a : ℂ) := ∀ i, AnalyticAt ℂ (fun t => u t i) a

variable {u : ℂ → Scalar l}

theorem poly_value (v : Scalar l) (x : ℂ) : (poly v).eval x = ∑ i, v i * x^i.val := by
  change Polynomial.evalRingHom x _ = _
  simp [poly]

theorem poly_degree (v : Scalar (l+1)) : (poly v).natDegree ≤ l :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)

theorem RegularAt.poly_analytic (h : RegularAt u a) (x : ℂ) :
    AnalyticAt ℂ (fun z : ℂ × ℂ => (poly (u z.1)).eval z.2) (a,x) := by
  simp_rw [poly_value]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((h i).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow _)

theorem RegularAt.poly_derivative (h : RegularAt u a) (x : ℂ) :
    HasDerivAt (fun t => (poly (u t)).eval x) ((poly (speed u a)).eval x) a := by
  simp_rw [poly_value]
  exact HasDerivAt.fun_sum fun i _ => (h i).differentiableAt.hasDerivAt.mul_const _

variable {v : ℂ → Columns d m → ℂ}

def polynomialFamily (v : ℂ → Columns d m → ℂ) (z : ℂ × ℂ) := evaluate (assemble d m (v z.1)) z.2

theorem RegularAt.analytic (h : RegularAt v a) (x : ℂ) : AnalyticAt ℂ (polynomialFamily v) (a,x) := by
  have hk (i j : Fin r) : AnalyticAt ℂ (fun z => polynomialFamily v z i j) (a,x) :=
    RegularAt.poly_analytic (u := fun t k => v t ⟨i,j,k⟩) (fun k => h ⟨i,j,k⟩) x
  have he : polynomialFamily v = fun z => ∑ i, ∑ j, polynomialFamily v z i j • (Matrix.single i j 1 : Mat r) := by
    funext t
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hk i j).smul analyticAt_const

theorem RegularAt.first (h : RegularAt v a) (x : ℂ) :
    HasDerivAt (fun t => polynomialFamily v (t,x)) (evaluate (assemble d m (speed v a)) x) a := by
  have hd := parameter_deriv (h.analytic x)
  apply hd.congr_deriv
  apply Matrix.ext
  intro i j
  exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt a hd).unique
    (RegularAt.poly_derivative (u := fun t k => v t ⟨i,j,k⟩) (fun k => h ⟨i,j,k⟩) x)

end Family

end Infinitesimal
end
end ZilberPink.Fuchsian
