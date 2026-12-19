import ZilberPink.ACCEntries

/-!
# Degree of the action on polynomial coefficients

The entries of right translation in the monomial basis have
degree at most the degree of the polynomials being translated.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows.Poly

open MvPolynomial
noncomputable section

private abbrev Vars (r : ℕ) := Fin r × Fin r
private abbrev RingPoly (r : ℕ) := MvPolynomial (Vars r) ℤ
private abbrev Outer (r : ℕ) := MvPolynomial (Vars r) (RingPoly r)

variable {r d : ℕ}

private def Bounded (p : Outer r) (d : ℕ) : Prop := ∀ e, (p.coeff e).totalDegree ≤ d

namespace Bounded

private theorem one : Bounded (1 : Outer r) 0 := by
  intro e
  rw [coeff_one]
  split_ifs <;> simp

private theorem mul {p q : Outer r} {a b : ℕ} (hp : Bounded p a) (hq : Bounded q b) :
    Bounded (p*q) (a+b) := by
  intro e
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (Nat.add_le_add (hp i.1) (hq i.2))

private theorem pow {p : Outer r} (hp : Bounded p 1) (n : ℕ) : Bounded (p^n) n := by
  induction n with
  | zero => simpa using (one (r := r))
  | succ n ih => rw [pow_succ]; exact mul ih hp

private theorem prod {p : Vars r → Outer r} {a : Vars r → ℕ} (s : Finset (Vars r))
    (hp : ∀ i, Bounded (p i) (a i)) : Bounded (∏ i ∈ s, p i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (r := r))
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi]; exact mul (hp i) ih

private theorem linear (a : Vars r) :
    Bounded (∑ k : Fin r, X (a.1,k) * C (X (k,a.2)) : Outer r) 1 := by
  intro e
  rw [coeff_sum]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [mul_comm,coeff_C_mul,coeff_X']
  split_ifs <;> simp

end Bounded

theorem totalDegree_universal (i j : Fin (width r d)) : (universal i j).totalDegree ≤ d := by
  let b := (exponent j).val
  let S := fun a : Vars r => (∑ k : Fin r, X (a.1,k) * C (X (k,a.2)) : Outer r)
  have h := Bounded.prod b.support (fun a => (Bounded.linear a).pow (b a))
  have h' : Bounded (∏ a ∈ b.support, (S a) ^ b a) (∑ a ∈ b.support, b a) := h
  have he : universal i j = coeff (exponent i).val (∏ a ∈ b.support, (S a) ^ b a) := by
    change coeff (exponent i).val (bind₁ S (basis (RingPoly r) r d j).val) = _
    rw [basis_val,bind₁_monomial,map_one,one_mul]
  rw [he]
  exact (h' _).trans (exponent j).property

end
end ZilberPink.DyadicOrbit.MatrixRows.Poly
