import ZilberPink.GaugeLineData
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Successive primitives of a holomorphic matrix equation on a disk
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace DiskFlow

open Metric
variable {r : ℕ} {x : ℂ} {R K : ℝ} {A : ℂ → Mat r}

def Next (A : ℂ → Mat r) (x : ℂ) (R : ℝ) (F G : ℂ → Mat r) :=
  G x = 0 ∧ ∀ z ∈ ball x R, HasDerivAt G (A z * F z) z

theorem exists_next {F : ℂ → Mat r} (ha : DifferentiableOn ℂ A (ball x R))
    (hf : DifferentiableOn ℂ F (ball x R)) : ∃ G, Next A x R F G := by
  obtain ⟨G,h⟩ := (ha.mul hf).isExactOn_ball
  exact ⟨fun z => G z - G x,sub_self _,fun z hz => (h z hz).sub_const _⟩

def series (A : ℂ → Mat r) (x : ℂ) (R : ℝ) : ℕ → ℂ → Mat r
  | 0 => fun _ => 1
  | n+1 => Classical.epsilon (Next A x R (series A x R n))

variable (ha : DifferentiableOn ℂ A (ball x R))
include ha

theorem next (n : ℕ) : Next A x R (series A x R n) (series A x R (n+1)) := by
  induction n with
  | zero => exact Classical.epsilon_spec (exists_next ha (differentiableOn_const _))
  | succ n ih =>
    exact Classical.epsilon_spec (exists_next ha fun z hz => (ih.2 z hz).differentiableAt.differentiableWithinAt)

theorem bound (hp : 0 < R) (hk : ∀ z ∈ ball x R, ‖A z‖ ≤ K)
    (n : ℕ) (z : ℂ) (hz : z ∈ ball x R) :
    ‖series A x R n z‖ ≤ (K*R)^n * ‖(1:Mat r)‖ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hk x (mem_ball_self hp))
  induction n generalizing z with
  | zero => simp [series]
  | succ n ih =>
    have h := next ha n
    have hd (t) (ht : t ∈ ball x R) : ‖A t * series A x R n t‖ ≤ K * ((K*R)^n * ‖(1:Mat r)‖) :=
      (norm_mul_le _ _).trans (mul_le_mul (hk t ht) (ih t ht) (norm_nonneg _) hK)
    have he := (convex_ball x R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h.2 t ht).hasDerivWithinAt) hd (mem_ball_self hp) hz
    rw [h.1,sub_zero] at he
    have ht : ‖z-x‖ ≤ R := by simpa only [dist_eq_norm] using (mem_ball.mp hz).le
    calc
      _ ≤ K * ((K*R)^n * ‖(1:Mat r)‖) * R := he.trans (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = _ := by rw [pow_succ];ring

end DiskFlow
end
end ZilberPink.Fuchsian
