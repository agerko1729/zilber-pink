import Mathlib.Analysis.Complex.Polynomial.Basic
import ZilberPink.ODImages
import ZilberPink.ODLinearize

/-!
# Testing every homogeneous equation of an orbit cone
-/

namespace ZilberPink.OrbitDescent

open Set MvPolynomial

variable {A I : Type}

theorem eval_of_powers {S : Set (I → ℂ)} {y : I → ℂ}
    (h : ∀ m, purePower m y ∈ Submodule.span ℂ (purePower m '' S))
    (p : MvPolynomial I ℂ) (hp : ∀ x ∈ S, ∀ t : ℂ, eval (t • x) p = 0) (t : ℂ) :
    eval (t • y) p = 0 := by
  have he : onLine y p = 0 := by
    ext m
    obtain ⟨L, hL⟩ := exists_linear_test p m
    rw [← hL, Polynomial.coeff_zero]
    have hi : Submodule.span ℂ (purePower m '' S) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      have hz : onLine u p = 0 := Polynomial.funext fun a => by
        rw [eval_onLine, hp _ hu, Polynomial.eval_zero]
      change L (purePower m u) = 0
      rw [hL, hz, Polynomial.coeff_zero]
    exact hi (h m)
  rw [← eval_onLine, he, Polynomial.eval_zero]

noncomputable def scaled (P : I → MvPolynomial A ℂ) (i : I) : MvPolynomial (Option A) ℂ :=
  X none * rename some (P i)

theorem values_scaled (P : I → MvPolynomial A ℂ) (u : Option A → ℂ) :
    values (scaled P) u = u none • values P (u ∘ some) := by
  ext i
  simp [scaled, values, eval_rename]

def coneEquations (P : I → MvPolynomial A ℂ) (p : MvPolynomial I ℂ) : Prop :=
  ∀ a (t : ℂ), eval (t • values P a) p = 0

theorem coneEquations_iff (P : I → MvPolynomial A ℂ) (p : MvPolynomial I ℂ) :
    coneEquations P p ↔ ∀ u, eval (values (scaled P) u) p = 0 := by
  constructor
  · intro h u
    rw [values_scaled]
    exact h _ _
  intro h a t
  specialize h (fun i => i.elim t a)
  rw [values_scaled] at h
  exact h

theorem cone_meet [Finite A] (P Q : I → MvPolynomial A ℂ)
    (h : ∀ p, coneEquations P p ↔ coneEquations Q p)
    (d : MvPolynomial A ℂ) (hd : ∃ a, eval a d ≠ 0) :
    ∃ (a b : A → ℂ) (t : ℂ), eval a d ≠ 0 ∧ eval b d ≠ 0 ∧ t ≠ 0 ∧ values P a = t • values Q b := by
  let e := scaled (fun _ : Unit => d) ()
  have he (u : Option A → ℂ) : eval u e = u none * eval (u ∘ some) d := by
    simp [e, scaled, eval_rename]
  have hn : e ≠ 0 := by
    obtain ⟨a, ha⟩ := hd
    intro hz
    have hh := he (fun i => i.elim 1 a)
    rw [hz, map_zero] at hh
    exact mul_ne_zero one_ne_zero ha hh.symm
  have hh (p : MvPolynomial I ℂ) := (coneEquations_iff P p).symm.trans ((h p).trans (coneEquations_iff Q p))
  obtain ⟨u, v, hu, hv, heq⟩ := same_equations_meet (scaled P) (scaled Q) hh hn hn
  rw [he, mul_ne_zero_iff] at hu hv
  rw [values_scaled, values_scaled] at heq
  refine ⟨_, _, (u none)⁻¹ * v none, hu.2, hv.2, mul_ne_zero (inv_ne_zero hu.1) hv.1, ?_⟩
  rw [mul_smul, ← heq, inv_smul_smul₀ hu.1]

end ZilberPink.OrbitDescent
