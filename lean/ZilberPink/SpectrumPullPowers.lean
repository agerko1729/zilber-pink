import ZilberPink.AdjointMotionMoments

/-!
# Detecting algebraicity of a trace by the moments of one positive power
-/

namespace ZilberPink.AdjointMotion

open Set Function Matrix Coordinates
noncomputable section

variable {r m : ℕ} {A : Mat r}

private def diagonalFrame (d : Vec r) : Frame (diagonal d) where
  B := 1
  det := by simp
  level := fun _ => 0
  diag := d
  chain j := by
    left
    ext i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
    change d i * (1 : Mat r) i j = d j * (1 : Mat r) i j
    by_cases h : i = j <;> simp [h]

theorem algebraic_trace_of_power_moments (hm : 0 < m) (h : ∀ i, IsAlgebraic ℚ (moments (A^m) i)) :
    IsAlgebraic ℚ A.trace := by
  obtain ⟨F⟩ := exists_frame A
  let d := fun i => F.diag i ^ m
  let G := diagonalFrame d
  have he (i) : moments (diagonal d) i = moments (A^m) i := by
    rw [moments,moments,←pow_mul,F.power_trace,G.power_trace]
    exact Finset.sum_congr rfl fun j _ => (pow_mul _ _ _).symm
  apply ArithmeticDerivation.detects
  intro δ
  have hk (j) : δ (F.diag j) = 0 := by
    by_cases hz : F.diag j = 0
    · rw [hz,map_zero]
    have hv : δ (F.diag j ^ m) = 0 := G.diag_killed δ (fun i => by rw [he];exact δ.kills (h i)) j
    rw [δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul] at hv
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))).resolve_left
      (pow_ne_zero _ hz)
  have ht := F.power_trace 1
  simp only [pow_one] at ht
  simp only [ht,map_sum,hk,Finset.sum_const_zero]

end
end ZilberPink.AdjointMotion
