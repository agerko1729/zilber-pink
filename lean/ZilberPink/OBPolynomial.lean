import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic

/-!
# Polynomial dependence in a possibly infinite-dimensional target

For example, a coefficient can be a whole regular function
on an affine chart. Scalar variables parametrize a finite
ansatz for the coefficients. Fixed linear operations such
as differentiation along the base preserve this dependence.
-/

namespace ZilberPink.OrbitDescent.Spread

open MvPolynomial

variable {I V W Z : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

inductive PolynomialFamily : ((I → ℂ) → V) → Prop
  | fixed (v : V) : PolynomialFamily (fun _ => v)
  | add {f g} : PolynomialFamily f → PolynomialFamily g → PolynomialFamily (fun x => f x + g x)
  | scale (p : MvPolynomial I ℂ) {f} : PolynomialFamily f → PolynomialFamily (fun x => eval x p • f x)

namespace PolynomialFamily

variable {f g : (I → ℂ) → V}

theorem linear (F : V →ₗ[ℂ] W) (h : PolynomialFamily f) :
    PolynomialFamily (fun x => F (f x)) := by
  induction h with
  | fixed v => exact fixed (F v)
  | add _ _ ha hb => simpa only [map_add] using ha.add hb
  | scale p _ ha => simpa only [map_smul] using scale p ha

theorem sub (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    PolynomialFamily (fun x => f x - g x) := by
  simpa only [map_neg, map_one, neg_one_smul, sub_eq_add_neg] using
    hf.add (scale (-1) hg)

theorem bilinear (F : V →ₗ[ℂ] W →ₗ[ℂ] Z) {q : (I → ℂ) → W}
    (hf : PolynomialFamily f) (hq : PolynomialFamily q) :
    PolynomialFamily (fun x => F (f x) (q x)) := by
  induction hf with
  | fixed v => exact hq.linear (F v)
  | add _ _ ha hb => simpa only [map_add, LinearMap.add_apply] using ha.add hb
  | scale p _ ha => simpa only [map_smul, LinearMap.smul_apply] using scale p ha

theorem dual (h : PolynomialFamily f) (a : Module.Dual ℂ V) :
    ∃ p : MvPolynomial I ℂ, ∀ x, eval x p = a (f x) := by
  induction h with
  | fixed v => exact ⟨C (a v), fun _ => eval_C _⟩
  | add _ _ ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    exact ⟨p + q, fun x => by rw [map_add, hp, hq, map_add]⟩
  | scale p _ ha =>
    obtain ⟨q, hq⟩ := ha
    exact ⟨p * q, fun x => by rw [map_mul, hq, map_smul, smul_eq_mul]⟩

theorem equations (h : PolynomialFamily f) :
    ∃ S : Set (MvPolynomial I ℂ), ∀ x, (∀ p ∈ S, eval x p = 0) ↔ f x = 0 := by
  choose p hp using h.dual
  refine ⟨Set.range p, fun x => ?_⟩
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ (f x)]
  exact ⟨fun hh a => (hp a x).symm.trans (hh _ (Set.mem_range_self a)),
    fun hh _ ⟨a, ha⟩ => ha ▸ (hp a x).trans (hh a)⟩

end PolynomialFamily

end ZilberPink.OrbitDescent.Spread
