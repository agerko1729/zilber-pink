import ZilberPink.EnergyPathConstants
import ZilberPink.MotionGradient

/-!
# Polynomial bounds for the cutoff depth

The constant is independent of both configurations, the
degree of the comparison cover and the marked energy.
-/

namespace ZilberPink.PathCover

open Energy

noncomputable section

private def massConstant : ℝ := 1 + 2 * Real.pi + 320 * energyLip

private theorem massConstant_pos : 0 < massConstant := by
  have hl := energyLip_nonneg
  unfold massConstant
  positivity

private theorem wordUpper_le {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    wordUpper M n ≤ massConstant * (1+M)^2 * (1+n) := by
  have hl := energyLip_nonneg
  unfold massConstant wordUpper
  rw [← sub_nonneg]
  ring_nf
  positivity

private def costConstant : ℝ := 2 * 16 * 128^2 / (Real.log 2)^2
private def depthConstant : ℝ := 1 + costConstant * 7200002^2 * massConstant

private theorem costConstant_nonneg : 0 ≤ costConstant := by
  unfold costConstant
  positivity

private theorem depthConstant_pos : 0 < depthConstant := by
  have hm := massConstant_pos
  have hc := costConstant_nonneg
  unfold depthConstant
  positivity

private theorem multiplier_le {M : ℝ} (hM : 0 ≤ M) (n : ℕ) :
    1 + 2 * (16 * 128^2 * (7200000*(M+1)+2)^2 * wordUpper M n / (Real.log 2)^2) ≤
      depthConstant * (1+M)^4 * (1+n) := by
  have hu := wordUpper_pos hM n
  have hc := costConstant_nonneg
  have h₁ : 1 ≤ (1+M)^4 * (1+(n:ℝ)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by simp)
  have h₂ : 7200000*(M+1)+2 ≤ 7200002*(1+M) := by linarith
  have h₃ := wordUpper_le hM n
  calc
    _ = 1 + costConstant * (7200000*(M+1)+2)^2 * wordUpper M n := by unfold costConstant; ring
    _ ≤ (1+M)^4 * (1+n) + costConstant * (7200002*(1+M))^2 * (massConstant * (1+M)^2 * (1+n)) := by
      gcongr
    _ = _ := by unfold depthConstant; ring

private theorem gradient_le (q : ℕ) : 1 + Motion.gradientCost q ≤ 100000000 * (1+(q:ℝ))^3 := by
  unfold Motion.gradientCost
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem wordDepth_polynomial :
    ∃ C : ℝ, 0 < C ∧ ∀ (q n d : ℕ) (t E : ℝ), 0 ≤ t → 0 < E →
      wordDepth (Motion.gradientCost q) n d t E ≤
        C * (1+q)^12 * (1+n)^6 * d^3 * (1+t)^2 * (1+4*E)^3 / E := by
  have hp := depthConstant_pos
  refine ⟨depthConstant * 100000000^4,by positivity,?_⟩
  intro q n d t E ht hE
  let M := Motion.gradientCost q
  have hM : 0 ≤ M := by unfold M Motion.gradientCost; positivity
  have hm := multiplier_le hM n
  have hg : 1+M ≤ 100000000 * (1+(q:ℝ))^3 := gradient_le q
  have hk : 1+t+(n:ℝ) ≤ (1+t)*(1+n) := by
    nlinarith only [mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ (depthConstant * (1+M)^4 * (1+n)) *
        ((d:ℝ)^3 * (n+1)^3 * (1+t+n)^2 * (1+4*E)^3 / E) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ (depthConstant * (100000000 * (1+q)^3)^4 * (1+n)) *
        ((d:ℝ)^3 * (n+1)^3 * ((1+t)*(1+n))^2 * (1+4*E)^3 / E) := by gcongr
    _ = _ := by rw [mul_pow,← pow_mul,show (3:ℕ)*4=12 from rfl,mul_pow,add_comm (n:ℝ) 1]; ring

end
end ZilberPink.PathCover
