import Mathlib.Analysis.Normed.Module.Connected
import ZilberPink.MASquare
import ZilberPink.TorusReal

/-!
# Recovering signs on the connected Hodge circle

It suffices to detect the square of each coordinate of a
tensor along a continuous family of conjugations. Its sign
cannot change independently along the circle.
-/

namespace ZilberPink.Coordinates

open Set

variable {r m k : ℕ}

theorem torusOperator_inverse (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0)
    {z : ℂ} (hz : z ≠ 0) : (torusOperator w a B z)⁻¹ = torusOperator w a B z⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← torusOperator_mul w a B hB, mul_inv_cancel₀ hz, torusOperator_one w a B hB]

namespace Tensor

private theorem circ_conn : IsPreconnected {t : ℂ | ‖t‖ = 1} := by
  have he : {t : ℂ | ‖t‖ = 1} = Metric.sphere 0 1 := by ext; simp
  rw [he]
  exact isPreconnected_sphere (by simp) _ _

variable (w : ℤ) (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0) (T : Mat r)
    (v : Word r m k → ℂ)

noncomputable def circleConj (B : Mat r) (t : ℂ) : Mat r :=
  torusOperator w a B t * T * torusOperator w a B t⁻¹

include hB in
theorem circleConj_constant
    (h : ∀ t : ℂ, ‖t‖ = 1 → Twist.proj m (k + k) w (square ((rho m k (circleConj w a T B t)).mulVec v)) =
      Twist.proj m (k + k) w (square v)) {z : ℂ} (hz : ‖z‖ = 1) :
    (rho m k (circleConj w a T B z)).mulVec v = (rho m k T).mulVec v := by
  let S := {t : ℂ | ‖t‖ = 1}
  have hn : ∀ z ∈ S, z ≠ 0 := by rintro _ hu rfl; simp [S] at hu
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) S := continuousOn_id.inv₀ hn
  have hs : MapsTo (fun z : ℂ => z⁻¹) S S := fun t ht => by simpa [S] using ht
  have hc := torusOperator_continuousOn w a B hn
  have he (i j) : ContinuousOn (fun t => circleConj w a T B t i j) S := by
    simp only [circleConj, Matrix.mul_apply]
    apply continuousOn_finsetSum Finset.univ
    intro l _
    apply ContinuousOn.mul _ ((hc l j).comp hi hs)
    exact continuousOn_finsetSum Finset.univ fun p _ => (hc i p).mul continuousOn_const
  have hh : ContinuousOn (fun t => (rho m k (circleConj w a T B t)).mulVec v) S :=
    continuousOn_pi.mpr fun i =>
      continuousOn_finsetSum _ fun j _ => (rho_continuousOn m k he i j).mul continuousOn_const
  have ht := constant_of_proj_square circ_conn hh h hz (show (1 : ℂ) ∈ S from norm_one)
  simpa only [circleConj, inv_one, torusOperator_one w a B hB, one_mul, mul_one] using ht

end Tensor
end ZilberPink.Coordinates
