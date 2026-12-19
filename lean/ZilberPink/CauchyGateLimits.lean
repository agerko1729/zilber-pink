import ZilberPink.CauchyGatePaths

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ} {L : ℝ}

/-- Control of the lower logarithmic bound uses the inverse estimate. -/
theorem abs_log_le (hL : 0 ≤ L) (hab : A*B = 1)
    (ha : ‖A‖ ≤ Real.exp L) (hb : ‖B‖ ≤ Real.exp L) :
    |Real.log ‖A‖| ≤ L ∧ |Real.log ‖B‖| ≤ L := by
  cases isEmpty_or_nonempty I
  · have hz (T : Matrix I I ℂ) : T = 0 := Subsingleton.elim _ _
    simp [hz A,hz B,hL]
  have hp : 1 ≤ ‖A‖ * ‖B‖ := by simpa [hab] using norm_mul_le A B
  have ha' : 0 < ‖A‖ := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (norm_nonneg _)
  have hb' : 0 < ‖B‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hp) (norm_nonneg _)
  have hm := Real.log_nonneg hp
  rw [Real.log_mul ha'.ne' hb'.ne'] at hm
  have hx := (Real.log_le_iff_le_exp ha').mpr ha
  have hy := (Real.log_le_iff_le_exp hb').mpr hb
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem Approx.logs {P Q : Matrix I I ℂ} {t M : ℝ} (h : Approx t M P A) (k : Approx t M Q B)
    (hab : A*B = 1) :
    |Real.log ‖A‖| ≤ (M-1)*t ∧ |Real.log ‖B‖| ≤ (M-1)*t := by
  have hu : 1+(M-1)*t ≤ Real.exp ((M-1)*t) := by linarith [Real.add_one_le_exp ((M-1)*t)]
  exact abs_log_le (mul_nonneg (sub_nonneg.mpr h.one_le) h.nonneg) hab (h.bound.trans hu) (k.bound.trans hu)

private theorem decay {C : ℝ} {f : ℕ → ℝ} (h : ∀ d, |f d| ≤ C*(1/2:ℝ)^d) :
    Tendsto f atTop (𝓝 0) := by
  have hp : Tendsto (fun d : ℕ => C*(1/2:ℝ)^d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C
  exact squeeze_zero_norm h hp

/-- Register sizes and lists may vary with the truncation length. The
logarithmic norms already converge before division by that length. -/
theorem limits {J : ℕ → Type} [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    {U V P Q : ∀ d, Matrix (J d) (J d) ℂ} {C : ℝ}
    (h : ∀ d, Approx ((1/2:ℝ)^d) C (P d) (U d) ∧ Approx ((1/2:ℝ)^d) C (Q d) (V d))
    (hi : ∀ d, U d * V d = 1) :
    Tendsto (fun d => ‖U d - P d‖) atTop (𝓝 0) ∧
    Tendsto (fun d => ‖V d - Q d‖) atTop (𝓝 0) ∧
    Tendsto (fun d => Real.log ‖U d‖) atTop (𝓝 0) ∧
    Tendsto (fun d => Real.log ‖V d‖) atTop (𝓝 0) := by
  have hm d := (h d).1.logs (h d).2 (hi d)
  refine ⟨decay (C := C-1) ?_,decay (C := C-1) ?_,decay (fun d => (hm d).1),decay (fun d => (hm d).2)⟩
  · intro d; rw [abs_of_nonneg (norm_nonneg _)]; exact (h d).1.error
  · intro d; rw [abs_of_nonneg (norm_nonneg _)]; exact (h d).2.error

end
end ZilberPink.CauchyGate
