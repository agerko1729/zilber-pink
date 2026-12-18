import ZilberPink.MonicFamily

/-!
# Separating one tuple from a finite box of roots

In each coordinate use a linear factor for every root other
than the specified value. Their product is nonzero there.
-/

namespace ZilberPink.PrimeChart

open MvPolynomial

theorem exists_root_separator {n d : ℕ} {f : Fin n → Polynomial (MvPolynomial (Fin d) ℂ)}
    (hm : ∀ i, (f i).Monic) (t : Fin d → ℂ) (x : Fin n → ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ y, (∀ i, (f i).eval₂ (eval t) (y i) = 0) →
      eval y q = eval x q → y = x := by
  classical
  let p := fun i => (f i).map (eval t)
  let S := fun i => (p i).roots.toFinset.erase (x i)
  let q : MvPolynomial (Fin n) ℂ := ∏ i, ∏ z ∈ S i, (X i - C z)
  have he (v : Fin n → ℂ) : eval v q = ∏ i, ∏ z ∈ S i, (v i - z) := by
    simp only [q, map_prod, map_sub, eval_X, eval_C]
  have hx : eval x q ≠ 0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun z hz =>
      sub_ne_zero.mpr (Finset.mem_erase.mp hz).1.symm
  refine ⟨q, fun y hy h => funext fun i => ?_⟩
  by_contra hn
  have hr : (p i).IsRoot (y i) := by
    change ((f i).map (eval t)).eval (y i) = 0
    rw [← Polynomial.eval₂_eq_eval_map, hy i]
  have hmem : y i ∈ S i := Finset.mem_erase.mpr
    ⟨hn, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((hm i).map (eval t)).ne_zero).mpr hr)⟩
  apply hx
  rw [← h, he]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero hmem (sub_self _))

end ZilberPink.PrimeChart
