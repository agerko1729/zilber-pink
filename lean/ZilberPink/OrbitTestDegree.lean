import ZilberPink.ODOrbit
import ZilberPink.UniformProjection

/-! Low powers detect cone equations of bounded degree. -/

namespace ZilberPink.OrbitDescent

open Set MvPolynomial
noncomputable section

variable {I ι α β : Type}

theorem degree_onLine (x : I → ℂ) (p : MvPolynomial I ℂ) : (onLine x p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  change (eval₂ Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X) (monomial m _)).natDegree ≤ _
  rw [eval₂_monomial,Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm)))
  intro i _
  have hi : (Polynomial.C (x i) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) hi)

theorem eval_of_low_powers {S : Set (I → ℂ)} {y : I → ℂ}
    (p : MvPolynomial I ℂ) (h : ∀ m ≤ p.totalDegree, purePower m y ∈ Submodule.span ℂ (purePower m '' S))
    (hp : ∀ x ∈ S, ∀ t : ℂ, eval (t • x) p = 0) (t : ℂ) :
    eval (t • y) p = 0 := by
  have he : onLine y p = 0 := by
    ext m
    by_cases hm : m ≤ p.totalDegree
    swap
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_onLine y p).trans_lt (lt_of_not_ge hm)),Polynomial.coeff_zero]
    obtain ⟨L, hL⟩ := exists_linear_test p m
    rw [← hL, Polynomial.coeff_zero]
    have hi : Submodule.span ℂ (purePower m '' S) ≤ L.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      have hz : onLine u p = 0 := Polynomial.funext fun a => by
        rw [eval_onLine, hp _ hu, Polynomial.eval_zero]
      change L (purePower m u) = 0
      rw [hL, hz, Polynomial.coeff_zero]
    exact hi (h m hm)
  rw [← eval_onLine, he, Polynomial.eval_zero]

variable [Fintype ι] [Fintype α] [DecidableEq α]

theorem degree_orbitPoly (x : Copies ι α β) (j) : (orbitPoly x j).totalDegree ≤ Fintype.card α := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,add_zero]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp [parameter]

theorem degree_scaled_orbitPoly (x : Copies ι α β) (j) :
    (scaled (orbitPoly x) j).totalDegree ≤ 1 + Fintype.card α := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le ?_)
  exact (totalDegree_rename_le _ _).trans (degree_orbitPoly x j)

end
end ZilberPink.OrbitDescent
