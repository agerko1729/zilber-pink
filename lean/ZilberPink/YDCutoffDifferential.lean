import ZilberPink.YDGradient
import ZilberPink.YDEnergyCutoff
import ZilberPink.YDLocalTest

/-!
# Differential of the product cutoff

The pointwise estimate uses the conformal density ρ and
the norm bound ‖d log e‖ ≤ ρ.
-/

namespace ZilberPink.Energy.Cutoff

open Set Filter Function
open scoped ContDiff

noncomputable section

def test (A : ℝ) (ψ e : ℂ → ℝ) (x : ℂ) : ℝ := ψ x * energy A (Real.log (e x))

def psiGrad (ψ ρ : ℂ → ℝ) (x : ℂ) : ℝ := ‖fderiv ℝ ψ x‖ / ρ x

def chiGrad (A : ℝ) (e : ℂ → ℝ) (x : ℂ) : ℝ := |deriv (energy A) (Real.log (e x))|

variable {A : ℝ} {ψ e ρ : ℂ → ℝ} {U : Set ℂ} {x : ℂ}

theorem local_test (hψ : LocallyLipschitzOn U ψ) (he : LocallyLipschitzOn U e) (hp : ∀ x ∈ U, 0 < e x)
    (A : ℝ) : LocallyLipschitzOn U (test A ψ e) := by
  have hl := Weak.local_comp (f := Real.log) he fun x hx => Real.contDiffAt_log.mpr (hp x hx).ne'
  exact Weak.local_mul hψ (Weak.local_comp hl fun _ _ => ((smooth_energy A).of_le (by simp)).contDiffAt)

theorem test_one (hψ : ψ x = 1) (hp : 0 < e x) (he : e x ≤ A / 2) : test A ψ e x = 1 := by
  rw [test,hψ,energy_one hp he,mul_one]

theorem test_nonneg (hψ : 0 ≤ ψ x) : 0 ≤ test A ψ e x :=
  mul_nonneg hψ (energy_mem _ _).1

theorem differential_bound (hψ : DifferentiableAt ℝ ψ x) (he : DifferentiableAt ℝ e x)
    (hp : 0 < e x) (hb : ψ x ∈ Icc 0 1) (hr : 0 < ρ x) (hd : ‖fderiv ℝ (Real.log ∘ e) x‖ ≤ ρ x)
    (A : ℝ) :
    - fderiv ℝ (test A ψ e) x (gradient (Weak.potential ∘ e) x) ≤
      (psiGrad ψ ρ x + chiGrad A e x) * (e x / (1+e x)^2) * (ρ x)^2 := by
  let f := Real.log ∘ e
  have hf : DifferentiableAt ℝ f x := (Real.hasDerivAt_log hp.ne').differentiableAt.comp x he
  have hχ := ((smooth_energy A).differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x hf.hasFDerivAt
  have ht : fderiv ℝ (test A ψ e) x =
      ψ x • (deriv (energy A) (f x) • fderiv ℝ f x) + energy A (f x) • fderiv ℝ ψ x :=
    (hψ.hasFDerivAt.mul hχ).fderiv
  have hu := energy_mem A (f x)
  have hnorm : ‖fderiv ℝ (test A ψ e) x‖ ≤ ‖fderiv ℝ ψ x‖ + chiGrad A e x * ρ x := by
    rw [ht]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hb.1,Real.norm_of_nonneg hu.1,Real.norm_eq_abs]
    apply le_trans (add_le_add (mul_le_of_le_one_left (by positivity) hb.2)
      (mul_le_of_le_one_left (norm_nonneg _) hu.2))
    rw [add_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) _
  have hn : 0 ≤ e x / (1+e x)^2 := by positivity
  have hg : ‖gradient (Weak.potential ∘ e) x‖ ≤ (e x / (1+e x)^2) * ρ x := by
    rw [Weak.potential_gradient he hp,norm_smul,Real.norm_of_nonneg hn,Weak.gradient_norm]
    exact mul_le_mul_of_nonneg_left hd hn
  calc
    _ ≤ ‖fderiv ℝ (test A ψ e) x (gradient (Weak.potential ∘ e) x)‖ := neg_le_abs _
    _ ≤ _ := (fderiv ℝ (test A ψ e) x).le_opNorm _
    _ ≤ (‖fderiv ℝ ψ x‖ + chiGrad A e x * ρ x) * ((e x / (1+e x)^2) * ρ x) :=
      mul_le_mul hnorm hg (norm_nonneg _) ((norm_nonneg _).trans hnorm)
    _ = _ := by unfold psiGrad; field_simp

end
end ZilberPink.Energy.Cutoff
