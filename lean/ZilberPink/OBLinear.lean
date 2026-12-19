import ZilberPink.OBPolynomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Varying finitely many coefficients in a fixed generating set
-/

namespace ZilberPink.OrbitDescent.Spread

open MvPolynomial

variable {I J V : Type} [AddCommGroup V] [Module ℂ V]

theorem PolynomialFamily.sum (s : Finset J) (f : J → (I → ℂ) → V)
    (h : ∀ j, PolynomialFamily (f j)) : PolynomialFamily (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .fixed 0
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

noncomputable def combine [Fintype J] (a : J → V) (x : J → ℂ) : V := ∑ j, x j • a j

theorem combine_family [Fintype J] (a : J → V) (u : J → I) :
    PolynomialFamily (fun x => combine a (x ∘ u)) := by
  refine PolynomialFamily.sum Finset.univ (fun j x => x (u j) • a j) fun j => ?_
  simpa only [eval_X] using PolynomialFamily.scale (X (R := ℂ) (u j)) (.fixed (a j))

theorem exists_combine {a : J → V} {v : V} (h : v ∈ Submodule.span ℂ (Set.range a)) :
    ∃ (s : Finset J) (x : s → ℂ), combine (fun j : s => a j.val) x = v := by
  classical
  obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨x.support, fun j => x j.val, ?_⟩
  change (∑ j : x.support, x j.val • a j.val) = v
  exact (Finset.sum_coe_sort x.support (fun j => x j • a j)).trans hx

end ZilberPink.OrbitDescent.Spread
