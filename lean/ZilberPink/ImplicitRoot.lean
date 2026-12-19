import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import ZilberPink.Base
import ZilberPink.TupleSpecialization

/-!
# A simple polynomial root as an analytic graph

Keep the parameter coordinates and replace the first coordinate
by the value of the polynomial. A nonzero derivative in that
coordinate makes the full derivative invertible. The local
inverse gives the unique nearby root over each parameter.
-/

namespace ZilberPink.Coordinates

open Filter Specialization
open scoped Topology

variable {n : ℕ}
local notation "K" => algebraicClosure ℚ ℂ

/-- Scalar implicit function theorem with a finite-dimensional parameter. -/
theorem analytic_simple_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : ℂ × E → ℂ} {z : ℂ} {x : E} {c : ℂ}
    (hF : AnalyticAt ℂ F (z, x)) (hz : F (z, x) = 0)
    (hd : HasDerivAt (fun w => F (w, x)) c z) (hc : c ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g x ∧ g x = z ∧
      ∀ᶠ t in 𝓝 (z, x), F t = 0 ↔ t.1 = g t.2 := by
  let Q := ContinuousLinearMap.snd ℂ ℂ (E)
  let J := fun t => (F t, Q t)
  let D := (fderiv ℂ F (z, x)).prod Q
  have hD : fderiv ℂ F (z, x) (1, 0) = c := by
    have hl : HasDerivAt (fun w : ℂ => (w, x)) (1, 0) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z x)
    exact (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt z hl).unique hd
  have hi : Function.Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a, b⟩ h
    have hb : b = 0 := congrArg Prod.snd h
    have ha : fderiv ℂ F (z, x) (a, b) = 0 := congrArg Prod.fst h
    rw [hb, show (a, (0 : E)) = a • ((1 : ℂ), (0 : E)) by simp,
      map_smul, hD, smul_eq_mul] at ha
    exact Prod.ext ((mul_eq_zero.mp ha).resolve_right hc) hb
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hJ : AnalyticAt ℂ J (z, x) := hF.prod (Q.analyticAt _)
  have h : HasStrictFDerivAt J e.toContinuousLinearMap (z, x) :=
    hF.hasStrictFDerivAt.prodMk Q.hasStrictFDerivAt
  let L := h.localInverse J e (z, x)
  have he : J (z, x) = (0, x) := Prod.ext hz rfl
  have hL : AnalyticAt ℂ L (J (z, x)) :=
    (h.toOpenPartialHomeomorph J).analyticAt_symm' h.mem_toOpenPartialHomeomorph_source
      hJ h.hasFDerivAt.fderiv
  have h₀ : L (0, x) = (z, x) := he ▸ h.localInverse_apply_image
  let g := fun y => (L (0, y)).1
  have hg : AnalyticAt ℂ g x := by
    rw [he] at hL
    exact analyticAt_fst.comp (hL.comp (analyticAt_const.prod analyticAt_id))
  refine ⟨g, hg, congrArg Prod.fst h₀, ?_⟩
  have ht : Tendsto (fun t : ℂ × E => ((0 : ℂ), t.2)) (𝓝 (z, x)) (𝓝 (J (z, x))) := by
    rw [he]
    exact (continuous_const.prodMk continuous_snd).tendsto _
  filter_upwards [h.eventually_left_inverse, ht.eventually h.eventually_right_inverse] with t hl hr
  change L (F t, t.2) = t at hl
  change (F (L (0, t.2)), (L (0, t.2)).2) = (0, t.2) at hr
  constructor
  · intro hf
    rw [hf] at hl
    exact congrArg Prod.fst hl.symm
  · intro hf
    have heq : L (0, t.2) = t := Prod.ext hf.symm (Prod.mk.inj hr).2
    rw [heq] at hr
    exact congrArg Prod.fst hr

/-- A polynomial with analytic coefficients near a parameter point.
The coefficient ring permits both arithmetic and complex equations. -/
theorem exists_analytic_root_of_coefficients {R : Type*} [CommRing R]
    (v : Vec n → R →+* ℂ) (p : Polynomial R) {z : ℂ} {x : Vec n}
    (ha : ∀ j, AnalyticAt ℂ (fun y => v y (p.coeff j)) x)
    (hz : p.eval₂ (v x) z = 0) (hd : p.derivative.eval₂ (v x) z ≠ 0) :
    ∃ g : Vec n → ℂ, AnalyticAt ℂ g x ∧ g x = z ∧
      ∀ᶠ t in 𝓝 (z, x), p.eval₂ (v t.2) t.1 = 0 ↔ t.1 = g t.2 := by
  have hF : AnalyticAt ℂ (fun t : ℂ × Vec n => p.eval₂ (v t.2) t.1) (z, x) := by
    simp only [Polynomial.eval₂_eq_sum_range]
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact ((ha j).comp_of_eq analyticAt_snd rfl).fun_mul (analyticAt_fst.fun_pow j)
  have hc : HasDerivAt (fun t => p.eval₂ (v x) t) (p.derivative.eval₂ (v x) z) z := by
    simpa only [Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using
      (p.map (v x)).hasDerivAt z
  exact analytic_simple_root hF hz hc hd

theorem hasDerivAt_specialized (p : Polynomial (MvPolynomial (Fin n) K)) (x : Vec n) (z : ℂ) :
    HasDerivAt (fun w => p.eval₂ (value x) w) (p.derivative.eval₂ (value x) z) z := by
  simpa only [Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using
    (p.map (value x)).hasDerivAt z

/-- Simple roots vary holomorphically and describe the entire zero
set in a neighborhood of the given pair. -/
theorem exists_analytic_root (p : Polynomial (MvPolynomial (Fin n) K)) {z : ℂ} {x : Vec n}
    (hz : p.eval₂ (value x) z = 0) (hd : p.derivative.eval₂ (value x) z ≠ 0) :
    ∃ g : Vec n → ℂ, AnalyticAt ℂ g x ∧ g x = z ∧
      ∀ᶠ t in 𝓝 (z, x), p.eval₂ (value t.2) t.1 = 0 ↔ t.1 = g t.2 := by
  apply exists_analytic_root_of_coefficients value p _ hz hd
  intro j
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (p.coeff j)

end ZilberPink.Coordinates
