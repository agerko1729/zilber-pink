import ZilberPink.KummerBounds

/-!
# A growing degree budget on the approximation disk
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section

open Metric

variable {m N : ℕ} {t : ℂ} {A : ℝ} (h : Majorant m t A)
include h

theorem times (hn : 0 < N) : Majorant (m*N) t (A^N) := by
  have hp : A ≤ A^N := le_self_pow₀ h.one hn.ne'
  refine ⟨h.large.trans hp,?_,?_,h.away.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))⟩
  · rw [Nat.cast_mul]
    have he : (m:ℝ)*N+1 ≤ ((m:ℝ)+1)^N := by
      simpa [add_comm,mul_comm] using one_add_mul_le_pow (by linarith [Nat.cast_nonneg (α := ℝ) m] : (-2:ℝ) ≤ m) N
    exact he.trans (pow_le_pow_left₀ (by positivity) h.degree _)
  · rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h.disk _

theorem small_eval {p : Polynomial ℂ} (hp : Bounds A 1 p) (hd : p.natDegree ≤ m)
    {y z : ℂ} (hy : p.eval y = 0) {s : ℝ} (hy' : ‖y-t‖ ≤ s) (hz : ‖z-t‖ ≤ s) (hs : s ≤ 1) :
    ‖p.eval z‖ ≤ A^5*s := by
  let B := closedBall (0:ℂ) (1+‖t‖)
  have hyb : y ∈ B := mem_closedBall_zero_iff.mpr (by linarith [norm_sub_norm_le y t])
  have hzb : z ∈ B := mem_closedBall_zero_iff.mpr (by linarith [norm_sub_norm_le z t])
  have he (x : ℂ) (hx : x ∈ B) : ‖deriv (fun v => p.eval v) x‖ ≤ A^4 := by
    rw [(p.hasDerivAt x).deriv]
    exact (hp.derivative h hd).eval h (derivative_degree hd) (mem_closedBall_zero_iff.mp hx)
  have hh := (convex_closedBall (0:ℂ) (1+‖t‖)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (p.hasDerivAt x).differentiableAt) he hyb hzb
  have hu : ‖z-y‖ ≤ 2*s := by
    have hv := dist_triangle z t y
    rw [dist_comm t y] at hv
    simp only [dist_eq_norm] at hv
    linarith
  calc
    _ ≤ A^4 * ‖z-y‖ := by simpa only [hy,sub_zero] using hh
    _ ≤ A^4 * (2*s) := mul_le_mul_of_nonneg_left hu (pow_nonneg h.pos.le _)
    _ ≤ _ := by
      rw [pow_succ A 4,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [h.large])
        ((norm_nonneg _).trans hz)) (pow_nonneg h.pos.le _)

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
