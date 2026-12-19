import ZilberPink.ACDAction
import ZilberPink.ACDUniform
import ZilberPink.ACDTest

/-!
# Negative weight estimates for the actual tensor representation

The derivative is taken on the tensor action of the inverse
twist. Only the integral coordinates modulo the first negative
weight subspace need a uniform bound.
-/

namespace ZilberPink.Coordinates.Tensor

open Filter Set NormedSpace WeightDescent
open scoped Topology Matrix.Norms.Frobenius

variable {m k r : ℕ} {w : ℤ} {a : Fin r → ℤ} {N : Mat r}
    (D : WeightDescent.Model (Word r m k))

theorem flow_eq_tensor
    (hd : ∀ u, HasDerivAt (fun z : ℂ => (rho m k (exp (z • N))).mulVec u) (D.N u) 0)
    {u : Space (Word r m k)} (hu : u ∈ D.W) (z : ℂ) :
    D.flow D.d z u = (rho m k (exp (z • N))).mulVec u := by
  let A := fun z : ℂ => (rho m k (exp (z • N))).mulVecLin
  refine D.flow_eq_action A ?_ ?_ hd u hu z
  · intro v
    change (rho m k (exp ((0:ℂ) • N))).mulVec v = v
    rw [zero_smul,exp_zero,rho_one,Matrix.one_mulVec]
  intro s t v
  change (rho m k (exp ((s+t) • N))).mulVec v =
    (rho m k (exp (s • N))).mulVec ((rho m k (exp (t • N))).mulVec v)
  rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left s).smul_right t),
    rho_mul,Matrix.mulVec_mulVec]

theorem finite_weight_sector {α : Type} {l : Filter α} {t z : α → ℂ} {H : ℂ → Mat r}
    (n : ℕ) (C : ℝ) (hH : ∀ i j, AnalyticAt ℂ (fun x => H x i j) 0)
    (h : LogPolynomial.Growth l t z) (hz : Tendsto (fun x => (z x).im) l atTop)
    (hd : ∀ u, HasDerivAt (fun b : ℂ => (rho m k (exp (b • (-N)))).mulVec u) (D.N u) 0)
    (hker : ∀ j ≤ D.d, (negativeTest m k w a (H 0)).toLinearMap.ker ≤ (D.P j).ker) :
    ∃ U : Finset (Word r m k → ℂ), ∀ᶠ x in l, ∀ u ∈ D.W, IntegralVec u → ‖D.J 0 u‖ ≤ C →
      ‖u‖ ≤ C * (1+‖z x‖)^n → negativeTest m k w a (exp (z x • N) * H (t x)) u = 0 →
      u ∈ U ∧ D.N u = 0 ∧ D.P D.d u = 0 := by
  obtain ⟨U,hU⟩ := D.finite_in_sector D.d n C (analytic_negativeTest m k w a hH).differentiableAt hker h hz
  refine ⟨U,?_⟩
  filter_upwards [hU] with x hx u hu hi hb he hp
  apply hx u hu hi hb he
  rw [flow_eq_tensor D hd hu]
  have hh := negativeTest_twist (exp (z x • (-N))) hp
  rw [smul_neg]
  rwa [smul_neg,← mul_assoc,← Matrix.exp_add_of_commute _ _ (Commute.refl (z x • N)).neg_left,
    neg_add_cancel,exp_zero,one_mul] at hh

end ZilberPink.Coordinates.Tensor
