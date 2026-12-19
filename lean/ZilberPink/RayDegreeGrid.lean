import ZilberPink.TowerGrowthLines
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Separating exponents by testing positive integral directions
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

abbrev Ex (k : ℕ) := Fin k → ℕ

variable {k : ℕ} {A : Type*}

def mon (u : Fin k → ℝ) (a : Ex k) : ℝ := ∏ i, u i ^ a i

/-- Only the sum of coefficients with the same exponent is determined. -/
theorem grid (S : Finset A) (e : A → Ex k) (c : A → ℂ)
    (h : ∀ m : Fin k → ℕ, (∀ i, 0 < m i) →
      ∑ a ∈ S, c a * (mon (fun i => m i) (e a) : ℂ) = 0)
    (b : Ex k) : ∑ a ∈ S with e a = b, c a = 0 := by
  classical
  let f : Ex k ≃ (Fin k →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let P := ∑ a ∈ S, MvPolynomial.monomial (f (e a)) (c a)
  let g : ℕ → ℂ := fun n => (n+1:ℕ)
  have hg : Injective g := fun x y hxy => by
    have he : x+1 = y+1 := by exact_mod_cast (show ((x+1:ℕ):ℂ) = ((y+1:ℕ):ℂ) from hxy)
    omega
  have hp : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => range g) (fun _ => infinite_range_of_injective hg)
    intro x hx
    choose n hn using fun i => hx i (mem_univ i)
    rw [map_zero,← h (fun i => n i + 1) (fun _ => Nat.succ_pos _)]
    simp only [P,map_sum,MvPolynomial.eval_monomial,mon,Complex.ofReal_prod,Complex.ofReal_pow]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finsupp.prod_fintype _ _ (by simp)]
    apply congrArg (c a * ·)
    refine Finset.prod_congr rfl fun i _ => ?_
    have he : f (e a) i = e a i := congrFun (f.symm_apply_apply _) i
    rw [he,← hn i]
    simp [g]
  have hh := congrArg (MvPolynomial.coeff (f b)) hp
  simpa only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,f.injective.eq_iff,
    MvPolynomial.coeff_zero,Finset.sum_filter] using hh
end
end ZilberPink.Coordinates.JointCusp.RayDegree
