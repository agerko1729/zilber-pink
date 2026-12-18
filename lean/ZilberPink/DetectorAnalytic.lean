import Mathlib.Analysis.Analytic.Constructions
import ZilberPink.DetectorAction

/-!
# Holomorphic tensor coefficients in a moving frame

At any parameter where the frame is holomorphic and invertible,
its inverse is holomorphic by the adjugate formula. The tensor
action uses only finite sums and products of its entries.
-/

namespace ZilberPink.Coordinates.Tensor

variable {d r : ℕ} {S : Vec d → Mat r} {u : Vec d}

private theorem det_analyticAt (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) u) :
    AnalyticAt ℂ (fun t => (S t).det) u := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ fun i _ => hS (σ i) i

private theorem inv_analyticAt (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) u)
    (hu : (S u).det ≠ 0) (i j : Fin r) :
    AnalyticAt ℂ (fun t => (S t)⁻¹ i j) u := by
  have ha : AnalyticAt ℂ (fun t => (S t).adjugate i j) u := by
    simp_rw [Matrix.adjugate_apply]
    apply det_analyticAt
    intro p q
    simp_rw [Matrix.updateRow_apply]
    split
    · exact analyticAt_const
    · exact hS p q
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_analyticAt hS).inv hu).mul ha

variable (m k : ℕ)

theorem rho_analyticAt (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) u)
    (i j : Word r m k) : AnalyticAt ℂ (fun t => rho m k (S t) i j) u := by
  have hp (p q : Option (Fin r)) : AnalyticAt ℂ (fun t => pad (S t) p q) u := by
    cases p <;> cases q
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact hS _ _
  unfold rho Plucker.power
  apply Finset.analyticAt_fun_prod
  intro l _
  unfold Stack.block
  split
  · exact Finset.analyticAt_fun_prod _ fun p _ => hp _ _
  · exact analyticAt_const

/-- Coordinates of a fixed tensor in a holomorphic frame. -/
theorem rho_inv_mulVec_analyticAt (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) u)
    (hu : (S u).det ≠ 0) (v : Word r m k → ℂ) (i : Word r m k) :
    AnalyticAt ℂ (fun t => (rho m k (S t)⁻¹).mulVec v i) u := by
  change AnalyticAt ℂ (fun t => ∑ j, rho m k (S t)⁻¹ i j * v j) u
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    (rho_analyticAt m k (inv_analyticAt hS hu) i j).fun_mul analyticAt_const

end ZilberPink.Coordinates.Tensor
