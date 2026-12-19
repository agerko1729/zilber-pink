import ZilberPink.MotionApprox
import ZilberPink.MotionSecant

/-!
# Complex slope estimates for compatible pairs
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (p : ι ↪ ℂ)

variable (s : Pair ι → ℂ)

def interpolate (x : ℂ) : ℂ := estimate p (Complex.re ∘ s) x • (1:ℂ) + estimate p (Complex.im ∘ s) x • Complex.I

theorem smooth_interpolate : ContDiff ℝ 1 (interpolate p s) :=
  ((smooth_estimate p _).smul contDiff_const).add ((smooth_estimate p _).smul contDiff_const)

theorem components_le (u v : ℝ) : ‖u • (1:ℂ) + v • Complex.I‖ ≤ |u|+|v| := by
  simpa only [norm_smul,Real.norm_eq_abs,Complex.norm_I,norm_one,mul_one] using norm_add_le (u • (1:ℂ)) (v • Complex.I)

theorem bounded_interpolate : ∃ M : ℝ, ∀ x, ‖interpolate p s x‖ ≤ M := by
  obtain ⟨A,hA⟩ := bounded_estimate p (Complex.re ∘ s)
  obtain ⟨B,hB⟩ := bounded_estimate p (Complex.im ∘ s)
  exact ⟨A+B,fun x => (components_le ..).trans (add_le_add (hA x) (hB x))⟩

theorem derivative_interpolate {x : ℂ} (hx : x ∉ range p) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (interpolate p s) x v‖ ≤ 12 / radius p x := by
  have hd (f : Pair ι → ℝ) := ((smooth_estimate p f).differentiable one_ne_zero x).hasFDerivAt
  unfold interpolate
  rw [(((hd _).smul_const (1:ℂ)).fun_add ((hd _).smul_const Complex.I)).fderiv]
  exact ((components_le ..).trans (add_le_add (estimate_bound p _ hx v hv)
    (estimate_bound p _ hx v hv))).trans_eq (by ring)

def cost (ι : Type*) [Fintype ι] [DecidableEq ι] : ℝ := 2*(Fintype.card (Pair ι)+3)

theorem interpolate_close (hs : Consistent p s) {x : ℂ} (hx : x ∉ range p) (a : Pair ι) :
    ‖interpolate p s x - s a‖ ≤ cost ι * penalty p a x := by
  have h₁ := estimate_close p (Complex.re ∘ s) hx a (fun b =>
    (le_abs_self (s a-s b).re).trans ((Complex.abs_re_le_norm _).trans (hs x hx a b)))
  have h₂ := estimate_close p (Complex.im ∘ s) hx a (fun b =>
    (le_abs_self (s a-s b).im).trans ((Complex.abs_im_le_norm _).trans (hs x hx a b)))
  let A := estimate p (Complex.re ∘ s) x - (s a).re
  let B := estimate p (Complex.im ∘ s) x - (s a).im
  rw [show interpolate p s x - s a = A • (1:ℂ) + B • Complex.I by
    unfold A B interpolate
    apply Complex.ext <;> simp]
  exact ((components_le A B).trans (add_le_add h₁ h₂)).trans_eq (by unfold cost; ring)

end
end ZilberPink.Energy.Motion
