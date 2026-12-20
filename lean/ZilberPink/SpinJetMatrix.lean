import ZilberPink.SpinJetRegular
import ZilberPink.SpinJetTruncate

/-!
# Arithmetic jets of matrix operations
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PlaneVariation Infinitesimal
variable {r : ℕ}

def Motion (δ : ArithmeticDerivation) (n : ℕ) (x : ℂ) (F U : ℂ → Mat r) : Prop :=
  ∀ i j, Drift δ n x (fun t => F t i j) (fun t => U t i j)

namespace Motion

variable {δ : ArithmeticDerivation} {n : ℕ} {x : ℂ} {F G U V : ℂ → Mat r}

theorem left (h : Motion δ n x F U) : AnalyticAt ℂ F x :=
  frobenius_analytic (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (h i j).left)

theorem right (h : Motion δ n x F U) : AnalyticAt ℂ U x :=
  frobenius_analytic (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (h i j).right)

theorem congr (h : Motion δ n x F U) (hf : F =ᶠ[𝓝 x] G) (hu : U =ᶠ[𝓝 x] V) : Motion δ n x G V :=
  fun i j => (h i j).congr (hf.mono fun _ he => congrArg (fun A => A i j) he)
    (hu.mono fun _ he => congrArg (fun A => A i j) he)

theorem zero : Motion δ n x (fun _ => (0:Mat r)) (fun _ => 0) := fun _ _ => Drift.zero

theorem fixed (R : RationalChange r) : Motion δ n x (fun _ => R.l) (fun _ => 0) := by
  intro i j
  have he : δ (R.l i j) = 0 := by
    obtain ⟨q,hq⟩ := R.l_rat i j
    rw [←hq];exact δ.kills (isAlgebraic_algebraMap q)
  simpa only [he,Matrix.zero_apply] using Drift.const (δ:=δ) (n:=n) (x:=x) (R.l i j)

theorem sub (h : Motion δ n x F U) (k : Motion δ n x G V) :
    Motion δ n x (fun t => F t-G t) (fun t => U t-V t) := fun i j => (h i j).sub (k i j)

theorem mul (h : Motion δ n x F U) (k : Motion δ n x G V) :
    Motion δ n x (fun t => F t * G t) (fun t => U t * G t + F t * V t) := by
  intro i j
  have he := Drift.sum Finset.univ (fun l _ => (h i l).mul (k l j))
  simpa only [Matrix.mul_apply,Matrix.add_apply,Finset.sum_add_distrib] using he

theorem comp {f u : ℂ → ℂ} (h : Motion δ n (f x) F U) (k : Drift δ n x f u) :
    Motion δ n x (F ∘ f) (fun t => U (f t) + u t • deriv F (f t)) := by
  intro i j
  refine ((h i j).comp k).congr .rfl ?_
  filter_upwards [k.left.continuousAt.eventually h.left.eventually_analyticAt] with t ht
  rw [deriv_matrix_entry ht.differentiableAt,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem exists_truncation (δ : ArithmeticDerivation) (n : ℕ) (hf : AnalyticAt ℂ F x) :
    ∃ U, Motion δ n x F U := by
  choose u hu using fun i j => Drift.exists_truncation δ n (LogDegree.analytic_entry hf i j)
  exact ⟨fun t i j => u i j t,hu⟩

end Motion
end
end ZilberPink.Fuchsian.SpinSquare
