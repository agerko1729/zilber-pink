import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic

/-!
# Rational operations on conjugate analytic germs

Start with two lists of analytic coordinate germs. Use the
same rational operations on both lists and conjugate scalar
constants. If each coordinate derivative is obtained this
way, the resulting pairs are closed under differentiation.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

variable {I : Type*}

inductive RationalPair (σ : ℂ ≃+* ℂ) (x y : ℂ → I → ℂ) : (ℂ → ℂ) → (ℂ → ℂ) → Prop
  | const (a : ℂ) : RationalPair σ x y (fun _ => a) (fun _ => σ a)
  | coord (i : I) : RationalPair σ x y (fun z => x z i) (fun z => y z i)
  | add {f g u v} : RationalPair σ x y f g → RationalPair σ x y u v →
      RationalPair σ x y (fun z => f z + u z) (fun z => g z + v z)
  | mul {f g u v} : RationalPair σ x y f g → RationalPair σ x y u v →
      RationalPair σ x y (fun z => f z * u z) (fun z => g z * v z)
  | inv {f g} : RationalPair σ x y f g → f 0 ≠ 0 → g 0 ≠ 0 →
      RationalPair σ x y (fun z => (f z)⁻¹) (fun z => (g z)⁻¹)
  | congr {f g u v} : RationalPair σ x y f g → f =ᶠ[𝓝 0] u → g =ᶠ[𝓝 0] v →
      RationalPair σ x y u v

structure ConjugateODE (σ : ℂ ≃+* ℂ) (x y : ℂ → I → ℂ) : Prop where
  left : ∀ i, AnalyticAt ℂ (fun z => x z i) 0
  right : ∀ i, AnalyticAt ℂ (fun z => y z i) 0
  start : ∀ i, σ (x 0 i) = y 0 i
  equation : ∀ i, RationalPair σ x y (deriv (fun z => x z i)) (deriv (fun z => y z i))

namespace RationalPair

variable {σ : ℂ ≃+* ℂ} {x y : ℂ → I → ℂ} {f g : ℂ → ℂ}

theorem start (h : RationalPair σ x y f g) (h₀ : ∀ i, σ (x 0 i) = y 0 i) :
    σ (f 0) = g 0 := by
  induction h with
  | const _ => rfl
  | coord i => exact h₀ i
  | add _ _ hu hv => simp [hu,hv]
  | mul _ _ hu hv => simp [hu,hv]
  | inv _ _ _ hu => simp [hu]
  | congr _ hu hv hi => rw [← hu.self_of_nhds, ← hv.self_of_nhds]; exact hi

theorem analytic (h : RationalPair σ x y f g) (H : ConjugateODE σ x y) :
    AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 := by
  induction h with
  | const _ => exact ⟨analyticAt_const, analyticAt_const⟩
  | coord i => exact ⟨H.left i, H.right i⟩
  | add _ _ hu hv => exact ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  | mul _ _ hu hv => exact ⟨hu.1.mul hv.1, hu.2.mul hv.2⟩
  | inv _ hf hg hu => exact ⟨hu.1.inv hf, hu.2.inv hg⟩
  | congr _ hu hv hi => exact ⟨hi.1.congr hu, hi.2.congr hv⟩

theorem neg (h : RationalPair σ x y f g) : RationalPair σ x y (fun z => -f z) (fun z => -g z) := by
  simpa using (RationalPair.const (σ := σ) (x := x) (y := y) (-1)).mul h

private lemma derivative_add {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
    (fun z => deriv u z + deriv v z) =ᶠ[𝓝 0] deriv (fun z => u z + v z) := by
  filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt] with z ha hb
  exact (deriv_fun_add ha.differentiableAt hb.differentiableAt).symm

private lemma derivative_mul {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
    (fun z => deriv u z * v z + u z * deriv v z) =ᶠ[𝓝 0] deriv (fun z => u z * v z) := by
  filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt] with z ha hb
  exact (deriv_fun_mul ha.differentiableAt hb.differentiableAt).symm

private lemma derivative_inv {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0) :
    (fun z => -deriv u z * ((u z)⁻¹ * (u z)⁻¹)) =ᶠ[𝓝 0] deriv (fun z => (u z)⁻¹) := by
  filter_upwards [hu.eventually_analyticAt, hu.continuousAt.eventually_ne hn] with z ha hb
  rw [deriv_fun_inv'' ha.differentiableAt hb, div_eq_mul_inv, ← inv_pow, pow_two]

theorem derivative (h : RationalPair σ x y f g) (H : ConjugateODE σ x y) :
    RationalPair σ x y (deriv f) (deriv g) := by
  induction h with
  | const a =>
    exact (RationalPair.const (σ := σ) (x := x) (y := y) 0).congr
      (.of_forall fun _ => by simp) (.of_forall fun _ => by simp)
  | coord i => exact H.equation i
  | add hu hv iu iv =>
    exact (iu.add iv).congr (derivative_add (hu.analytic H).1 (hv.analytic H).1)
      (derivative_add (hu.analytic H).2 (hv.analytic H).2)
  | mul hu hv iu iv =>
    exact ((iu.mul hv).add (hu.mul iv)).congr (derivative_mul (hu.analytic H).1 (hv.analytic H).1)
      (derivative_mul (hu.analytic H).2 (hv.analytic H).2)
  | inv hu hf hg iu =>
    have hh := hu.inv hf hg
    exact (iu.neg.mul (hh.mul hh)).congr
      (derivative_inv (hu.analytic H).1 hf) (derivative_inv (hu.analytic H).2 hg)
  | congr _ hu hv ih => exact ih.congr hu.deriv hv.deriv

theorem iterated (h : RationalPair σ x y f g) (H : ConjugateODE σ x y) (n : ℕ) :
    σ (iteratedDeriv n f 0) = iteratedDeriv n g 0 := by
  induction n generalizing f g with
  | zero => simpa using h.start H.start
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih (h.derivative H)

end RationalPair

end ZilberPink.OrbitDescent.Jet
