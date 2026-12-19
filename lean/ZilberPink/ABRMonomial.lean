import ZilberPink.ABIMonomials

/-!
# A monomial is a single padded tensor coordinate

The row and column positions of every variable are
recorded in two ordered tuples. Unused slots select
the trivial summand.
-/

namespace ZilberPink.Coordinates.Tensor

open MvPolynomial
noncomputable section

variable {r : ℕ}

theorem monomial_slot (d : ℕ) (e : Fin (r*r) →₀ ℕ) (he : e.degree ≤ d) :
    ∃ i j : Slot r d, ∀ T : Mat r,
      eval (EndHodge.pack T) (monomial e 1) = act d T i j := by
  classical
  induction d generalizing e with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff e).mp (Nat.eq_zero_of_le_zero he)]
    exact ⟨fun _ => none,fun _ => none,by intro T; simp [act]⟩
  | succ d ih =>
    by_cases hz : e = 0
    · subst e
      exact ⟨fun _ => none,fun _ => none,by intro T; simp [act,pad]⟩
    obtain ⟨a,ha⟩ : ∃ a, e a ≠ 0 := by
      by_contra! h
      exact hz (Finsupp.ext (fun i => h i))
    let f := e - Finsupp.single a 1
    have he' : e = Finsupp.single a 1 + f :=
      (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr ha))).symm
    rw [he',map_add,Finsupp.degree_single] at he
    obtain ⟨i,j,hij⟩ := ih f (by omega)
    let b := finProdFinEquiv.symm a
    refine ⟨Fin.cons (some b.1) i,Fin.cons (some b.2) j,fun T => ?_⟩
    rw [he',monomial_single_add,pow_one,eval_mul,eval_X,hij T]
    simp [act,Fin.prod_univ_succ,pad,b,EndHodge.pack]

end
end ZilberPink.Coordinates.Tensor
