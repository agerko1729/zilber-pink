import ZilberPink.YGBase

/-!
# Exponential truncation at finite punctures and infinity
-/

namespace ZilberPink.Energy.Cutoff

open Set MeasureTheory

noncomputable section

def depthRegion (P : Finset ℂ) (ε R T : ℝ) : Set ℂ := truncated P (R*Real.exp T) (ε*Real.exp (-T))

variable {P : Finset ℂ} {ε R T V : ℝ} {ρ : ℂ → ℝ}

theorem exists_planarCutoff (hε : 0 < ε) (hR : 0 < R) (hT : 0 < T)
    (hm : Measurable ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hc : ContinuousOn ρ (P : Set ℂ)ᶜ) (hp : ∀ z ∉ P, 0 < ρ z)
    (hin : ∀ p ∈ P, ∀ z, 0 < dist z p → dist z p < ε → ρ z ≤ 1/(Real.log (ε/dist z p)*dist z p))
    (hout : ∀ z, R < ‖z‖ → ρ z ≤ 1/(Real.log (‖z‖/R)*‖z‖))
    (harea : (∫ z in depthRegion P ε R (2*T), (ρ z)^2) ≤ V*(P.card+1)) :
    ∃ ψ, PlanarCutoff (P : Set ℂ)ᶜ (depthRegion P ε R (2*T)) ψ ρ (P.card+1) T (2*Real.pi) V ∧
      ∀ z ∈ depthRegion P ε R T, ψ z = 1 := by
  let a := ε*Real.exp (-(2*T))
  let b := ε*Real.exp (-T)
  let r := R*Real.exp T
  let s := R*Real.exp (2*T)
  have ha : 0 < a := mul_pos hε (Real.exp_pos _)
  have hr : 0 < r := mul_pos hR (Real.exp_pos _)
  have hab : a < b := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hε
  have hrs : r < s := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hR
  have hi (p : ℂ) (hP : p ∈ P) (z : ℂ) (hz : dist z p ∈ Icc a b) : ρ z ≤ 1/(T*dist z p) := by
    have hv := ha.trans_le hz.1
    have hb : b < ε := mul_lt_of_lt_one_right hε (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT))
    have h : T ≤ Real.log (ε/dist z p) := by
      have hl := Real.log_le_log hv hz.2
      rw [show b = ε*Real.exp (-T) from rfl,Real.log_mul hε.ne' (Real.exp_ne_zero _),Real.log_exp] at hl
      rw [Real.log_div hε.ne' hv.ne']
      linarith
    exact (hin p hP z hv (hz.2.trans_lt hb)).trans (one_div_le_one_div_of_le (mul_pos hT hv)
      (mul_le_mul_of_nonneg_right h hv.le))
  have ho (z : ℂ) (hz : ‖z‖ ∈ Icc r s) : ρ z ≤ 1/(T*‖z‖) := by
    have hv := hr.trans_le hz.1
    have hb : R < r := lt_mul_of_one_lt_right hR (Real.one_lt_exp_iff.mpr hT)
    have h : T ≤ Real.log (‖z‖/R) := by
      have hl := Real.log_le_log hr hz.1
      rw [show r = R*Real.exp T from rfl,Real.log_mul hR.ne' (Real.exp_ne_zero _),Real.log_exp] at hl
      rw [Real.log_div hv.ne' hR.ne']
      linarith
    exact (hout z (hb.trans_le hz.1)).trans (one_div_le_one_div_of_le (mul_pos hT hv)
      (mul_le_mul_of_nonneg_right h hv.le))
  exact ⟨punctured P a b r s,planarCutoff_punctured ha hab hr hrs hm hn hc hp hi ho harea,
    fun _ hz => punctured_one hab hrs hz⟩

end
end ZilberPink.Energy.Cutoff
