import ZilberPink.BelyiDegree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fibers and the analytic covering of a polynomial
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

def lifted (p : Poly) : Polynomial ℂ := p.map (algebraMap ℚ ℂ)

theorem lifted_eval (p : Poly) (x : ℂ) : (lifted p).eval x = value p x :=
  eval_map_algebraMap p x

theorem lifted_deriv (p : Poly) (x : ℂ) : (lifted p).derivative.eval x = value p.derivative x := by
  rw [lifted,derivative_map]
  exact lifted_eval _ _

variable {p : Poly} (hp : 0 < p.natDegree)

include hp in
theorem onto : Surjective (value p) := by
  rw [← funext (lifted_eval p)]
  exact IsAlgClosed.eval_surjective (by simpa [lifted] using hp.ne')

include hp in
theorem finite_fiber (y : ℂ) : (value p ⁻¹' {y}).Finite := by
  have hn : lifted p ≠ C y := by
    intro h
    have he : 0 < (lifted p).natDegree := by simpa [lifted] using hp
    simp [h] at he
  rw [← funext (lifted_eval p),preimage_eval_singleton hn]
  exact rootSet_finite _ _

include hp in
theorem algebraic_of_value {x : ℂ} (hx : IsAlgebraic ℚ (value p x)) : IsAlgebraic ℚ x := by
  let q := minpoly ℚ (value p x)
  have hq : 0 < q.natDegree := minpoly.natDegree_pos hx.isIntegral
  have hd : 0 < (q.comp p).natDegree := by rw [natDegree_comp]; exact Nat.mul_pos hq hp
  refine ⟨q.comp p,ne_zero_of_natDegree_gt hd,?_⟩
  rw [aeval_comp]
  exact minpoly.aeval ℚ _

theorem Pass.covering {S T : Set ℂ} (h : Pass p S T) : IsCoveringMapOn (value p) Tᶜ := by
  rw [← funext (lifted_eval p)]
  refine (lifted p).isCoveringMapOn_eval.mono ?_
  rintro w hw ⟨z,hz,rfl⟩
  change (lifted p).derivative.eval z = 0 at hz
  rw [lifted_deriv] at hz
  change (lifted p).eval z ∉ T at hw
  rw [lifted_eval] at hw
  exact hw (h.mem (Or.inr hz))

end
end ZilberPink.Belyi
