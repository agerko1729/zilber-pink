import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Holomorphic logarithms and square roots on a disk

Prescribe the principal logarithm at the center and
integrate the logarithmic derivative. No branch cut
is imposed on the original function.
-/

namespace ZilberPink.Schottky

open Metric Set

variable {f : ℂ → ℂ} {a : ℂ} {r : ℝ}

theorem exists_log (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hn : ∀ z ∈ ball a r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧ g a = Complex.log (f a) ∧
      ∀ z ∈ ball a r, Complex.exp (g z) = f z := by
  obtain ⟨g,h₀,hg⟩ := ((hf.deriv isOpen_ball).div hf hn).isExactOn_ball.with_val_at a (Complex.log (f a))
  refine ⟨g,fun z hz => (hg z hz).differentiableAt.differentiableWithinAt,h₀,fun z hz => ?_⟩
  let u := fun t => Complex.exp (g t) / f t
  have hd (t) (ht : t ∈ ball a r) : HasDerivAt u 0 t := by
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
    apply (((hg t ht).cexp).div h (hn t ht)).congr_deriv
    change (Complex.exp (g t) * (deriv f t / f t) * f t - Complex.exp (g t) * deriv f t) / f t ^ 2 = 0
    rw [mul_assoc,div_mul_cancel₀ _ (hn t ht),sub_self,zero_div]
  have he : u z = u a := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv) hz (mem_ball_self hr)
  have h₁ : u a = 1 := by simp [u,h₀,Complex.exp_log (hn a (mem_ball_self hr)),hn a (mem_ball_self hr)]
  exact (div_eq_one_iff_eq (hn z hz)).mp (he.trans h₁)

theorem exists_sqrt (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball a r))
    (hn : ∀ z ∈ ball a r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball a r) ∧ ∀ z ∈ ball a r, g z ^ 2 = f z := by
  obtain ⟨g,hg,_,he⟩ := exists_log hr hf hn
  refine ⟨fun z => Complex.exp (g z / 2),(hg.div_const 2).cexp,fun z hz => ?_⟩
  change Complex.exp (g z / 2)^2 = f z
  rw [pow_two,← Complex.exp_add,add_halves,he z hz]

end ZilberPink.Schottky
