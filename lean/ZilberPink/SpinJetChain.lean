import ZilberPink.SpinJetBasic

/-!
# Product and chain rules for arithmetic variation of analytic jets
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Drift

variable {δ : ArithmeticDerivation} {x : ℂ} {n : ℕ} {f g u v : ℂ → ℂ}

theorem mul (h : Drift δ n x f g) (k : Drift δ n x u v) :
    Drift δ n x (fun t => f t * u t) (fun t => g t * u t + f t * v t) := by
  induction n generalizing f g u v with
  | zero => exact init (h.left.mul k.left) ((h.right.mul k.left).add (h.left.mul k.right))
  | succ n ih =>
    refine succ (h.left.mul k.left) ((h.right.mul k.left).add (h.left.mul k.right)) ?_ ?_
    · rw [δ.leibniz,smul_eq_mul,smul_eq_mul,h.value,k.value,
        deriv_fun_mul h.left.differentiableAt k.left.differentiableAt]
      ring
    have hh := (ih h.derivative (k.mono n.le_succ)).add (ih (h.mono n.le_succ) k.derivative)
    refine hh.congr ?_ ?_
    · filter_upwards [h.left.eventually_analyticAt,k.left.eventually_analyticAt] with t hf hu
      exact (deriv_fun_mul hf.differentiableAt hu.differentiableAt).symm
    filter_upwards [h.left.eventually_analyticAt,k.left.eventually_analyticAt,
      h.right.eventually_analyticAt,k.right.eventually_analyticAt] with t hf hu hg hv
    have he := ((hg.differentiableAt.hasDerivAt.mul hu.differentiableAt.hasDerivAt).add
      (hf.differentiableAt.hasDerivAt.mul hv.differentiableAt.hasDerivAt)).deriv
    change deriv (fun t => g t * u t + f t * v t) t = _ at he
    rw [he]
    ring

theorem sum {I : Type*} (S : Finset I) {a b : I → ℂ → ℂ}
    (h : ∀ i ∈ S, Drift δ n x (a i) (b i)) :
    Drift δ n x (fun t => ∑ i ∈ S, a i t) (fun t => ∑ i ∈ S, b i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (δ:=δ) (n:=n) (x:=x)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp (h : Drift δ n (u x) f g) (k : Drift δ n x u v) :
    Drift δ n x (f ∘ u) (fun t => g (u t) + deriv f (u t) * v t) := by
  induction n generalizing f g with
  | zero => exact init (h.left.comp k.left) ((h.right.comp k.left).add ((h.left.deriv.comp k.left).mul k.right))
  | succ n ih =>
    refine succ (h.left.comp k.left) ((h.right.comp k.left).add ((h.left.deriv.comp k.left).mul k.right)) ?_ ?_
    · rw [Function.comp_apply,h.value,k.value,
        (h.left.differentiableAt.hasDerivAt.comp x k.left.differentiableAt.hasDerivAt).deriv]
      ring
    have hh := (ih h.derivative (k.mono n.le_succ)).mul k.derivative
    refine hh.congr ?_ ?_
    · filter_upwards [k.left.eventually_analyticAt,k.left.continuousAt.eventually h.left.eventually_analyticAt]
        with t hu hf
      exact (hf.differentiableAt.hasDerivAt.comp t hu.differentiableAt.hasDerivAt).deriv.symm
    filter_upwards [k.left.eventually_analyticAt,k.right.eventually_analyticAt,
      k.left.continuousAt.eventually h.left.eventually_analyticAt,
      k.left.continuousAt.eventually h.right.eventually_analyticAt] with t hu hv hf hg
    have h₁ := hg.differentiableAt.hasDerivAt.comp t hu.differentiableAt.hasDerivAt
    have h₂ := hf.deriv.differentiableAt.hasDerivAt.comp t hu.differentiableAt.hasDerivAt
    have he := (h₁.add (h₂.mul hv.differentiableAt.hasDerivAt)).deriv
    change deriv (fun t => g (u t) + deriv f (u t) * v t) t = _ at he
    rw [he]
    simp only [Function.comp_apply]
    ring

end Drift
end
end ZilberPink.Fuchsian.SpinSquare
