import ZilberPink.CMAtInfinity
import ZilberPink.TannakianFinite

/-!
# Finite witnesses for all equations of bounded bidegree
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace AtInfinity

open Polynomial

variable {X : Type} (u v : X → ℂ) (d e : ℕ)

theorem value_eq_sum (P : Bivar) (hd : P.natDegree ≤ d)
    (he : ∀ i, (P.coeff i).natDegree ≤ e) (x y : ℂ) :
    value P x y = ∑ i : Fin (d+1), ∑ j : Fin (e+1), (P.coeff i.val).coeff j.val * (x^i.val * y^j.val) := by
  rw [value,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd),← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change (P.coeff i.val).eval y * x^i.val = _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (he _)),← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem witnesses :
    ∃ T : Finset X, ∀ P : Bivar, P.natDegree ≤ d → (∀ i, (P.coeff i).natDegree ≤ e) →
      (∀ x ∈ T, value P (u x) (v x) = 0) → ∀ x, value P (u x) (v x) = 0 := by
  let w := fun i : Fin (d+1) × Fin (e+1) => fun x => u x ^ i.1.val * v x ^ i.2.val
  let U := Submodule.span ℂ (range w)
  obtain ⟨T,hT⟩ := Tannakian.finite_evaluations U (Submodule.fg_span (finite_range w))
  refine ⟨T,fun P hd he h x => ?_⟩
  let F := fun x => value P (u x) (v x)
  have hm : F ∈ U := by
    have hh : F = ∑ i : Fin (d+1), ∑ j : Fin (e+1), (P.coeff i.val).coeff j.val • w (i,j) := by
      funext x
      simp only [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,w]
      exact value_eq_sum d e P hd he _ _
    rw [hh]
    exact U.sum_mem fun i _ => U.sum_mem fun j _ =>
      U.smul_mem _ (Submodule.subset_span (mem_range_self (i,j)))
  exact congrFun (hT F hm _ U.zero_mem h) x

end AtInfinity
end
end ZilberPink.Legendre
