import ZilberPink.EllipticPeriods.VectorBound
import ZilberPink.PlaneCurves.Approximation
import ZilberPink.PlaneCurves.Multiplier

/-!
# A discriminant separation bound at a finite elliptic limit
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
noncomputable section

def DiscMeasure (η : ℂ) : Prop :=
  ∃ (τ : ℂ), 0 < τ.im ∧ Andre.j τ = η ∧ ∃ (A p : ℕ), ∀ k β, RatioLog.Bounded β k k →
    ∀ a c : ℤ, |a| ≤ 2^k → |c| ≤ 2^k → (a ≠ 0 ∨ c ≠ 0) →
      ((2:ℝ)^(A*k^p))⁻¹ < ‖β-((a:ℂ)-c*τ)^12 * disc τ‖

theorem log_estimate (A p e k : ℕ) {x v D T : ℝ} (hx : 0 < x)
    (hD : 1 ≤ D) (hT : 1 ≤ T) (hk : (k:ℝ) ≤ D*T)
    (hv : ((2:ℝ)^(A*k^p))⁻¹ ≤ v) (he : v^e*x ≤ ((2:ℝ)^k)^(12*e)) :
    Real.log x ≤ (e:ℝ)*((A:ℝ)*D^p+12*D)*T^(p+1) := by
  have ht := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv e) hx.le).trans he
  rw [inv_pow,inv_mul_le_iff₀ (by positivity : 0 < ((2:ℝ)^(A*k^p))^e)] at ht
  have hg := Real.log_le_log hx ht
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hg
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hf : (k:ℝ)^p ≤ D^p*T^(p+1) := calc
    _ ≤ (D*T)^p := pow_le_pow_left₀ (by positivity) hk p
    _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (by omega)) (by positivity)
  have hu : (k:ℝ) ≤ D*T^(p+1) := hk.trans (mul_le_mul_of_nonneg_left
    (by simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ p+1 by omega)) (by positivity))
  calc
    _ ≤ (e:ℝ)*((A:ℝ)*(k:ℝ)^p+12*k)*Real.log 2 := by linarith only [hg]
    _ ≤ (e:ℝ)*((A:ℝ)*(k:ℝ)^p+12*k) := mul_le_of_le_one_right (by positivity) hl
    _ ≤ (e:ℝ)*((A:ℝ)*(D^p*T^(p+1))+12*(D*T^(p+1))) := by gcongr
    _ = _ := by ring

end
end ZilberPink.Legendre.CM.Node.HeckeTarget

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

theorem algebraic_measure {η : ℂ} (hη : IsAlgebraic ℚ η) : DiscMeasure η := by
  obtain ⟨u,h₀,h₁,hu⟩ := exists_jInvariant η
  let τ := (Patch.pick u).value u
  have hτ : 0 < τ.im := (Patch.pick u).positive_value (Patch.covers h₀ h₁)
  have h : Delta.J τ + 768 = η := (Delta.J_patch _ (Patch.covers h₀ h₁)).trans hu
  obtain ⟨C,e,hb⟩ := Schneider.ExpPeriod.algebraic_discriminant_bound hτ (h.symm ▸ hη)
  exact ⟨τ,hτ,h,C,e,hb⟩

end ZilberPink.Legendre.CM.Node.HeckeTarget
