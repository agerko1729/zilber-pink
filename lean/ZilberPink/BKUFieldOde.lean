import ZilberPink.BKUFieldEquation
import ZilberPink.BaseDeRham

/-!
# The induced differential equation on a single de Rham column
-/

namespace ZilberPink.Coordinates.CovariantRow

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module
variable {m n r : ℕ}

variable {x : Vec n} {C : Specialization.Chart x m} {c S : Vec m → Mat r}

def column (c : Vec m → Mat r) (u : Vec r) (t : Vec m) : Vec r := (c t).mulVec u

theorem analytic_column (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0) (u : Vec r) :
    AnalyticAt ℂ (column c u) 0 := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hc i k).fun_mul analyticAt_const

theorem derivative_column {t : Vec m} (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) t)
    (u : Vec r) (a : Vec m) (j : Fin r) :
    fderiv ℂ (fun s => column c u s j) t a = (derivativeAt c t a).mulVec u j := by
  have hu (k : Fin r) : AnalyticAt ℂ (fun _ : Vec m => u k) t := analyticAt_const
  unfold column Matrix.mulVec dotProduct
  rw [fderiv_fun_sum (fun k _ => ((hc j k).fun_mul (hu k)).differentiableAt),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (hc j k).differentiableAt (hu k).differentiableAt]
  simp [derivativeAt,mul_comm]

variable (D : BaseDeRham C.g c S)

def ofDeRham (hC : C.Regular) : Equation C r where
  reg := hC
  A t i := -(∑ j, fderiv ℂ C.g t (Pi.single i 1) j • D.Γ t j)
  coefficients i k j := by
    have h : RegularOverAlgebraics C.g (fun t => ∑ b, fderiv ℂ C.g t (Pi.single i 1) b * D.Γ t b k j) :=
      RegularOverAlgebraics.sum Finset.univ fun b => (hC.partial i b).mul (D.connectionRegular b k j)
    obtain ⟨p,q,hp⟩ := h
    refine ⟨-p,q,?_⟩
    filter_upwards [hp] with t ht
    simp only [Matrix.neg_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,MvPolynomial.eval₂_neg,neg_div]
    exact ⟨ht.1,congrArg Neg.neg ht.2⟩

theorem solves_column (hC : C.Regular) (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0)
    (u : Vec r) : (ofDeRham D hC).Solution (column c u) := by
  refine ⟨analytic_column hc u,?_⟩
  have ha := eventually_all.mpr fun i => eventually_all.mpr fun j => (hc i j).eventually_analyticAt
  filter_upwards [ha,D.horizontal] with t h ht i j
  rw [along,derivative_column h,ht,←Matrix.neg_mul]
  exact congrFun (Matrix.mulVec_mulVec _ _ _).symm j

end
end ZilberPink.Coordinates.CovariantRow
