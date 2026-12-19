import ZilberPink.RiemannModelSymmetry

/-!
# The exceptional fibers of a generically separating coordinate
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

variable {I : Type} [Fintype I] [DecidableEq I]

private def diff (u : I → ℂ) (i j : I) := if i = j then 1 else u i - u j

private def pairs : MvPolynomial I ℂ :=
  ∏ i, ∏ j, if i = j then 1 else MvPolynomial.X i - MvPolynomial.X j

private theorem eval_pairs (u : I → ℂ) : MvPolynomial.eval u pairs = ∏ i, ∏ j, diff u i j := by
  simp only [pairs,map_prod,apply_ite,map_one,map_sub,MvPolynomial.eval_X,diff]

private theorem perm_pairs (u : I → ℂ) (e : Equiv.Perm I) :
    MvPolynomial.eval (u ∘ e) pairs = MvPolynomial.eval u pairs := by
  have h (i j) : diff (u ∘ e) i j = diff u (e i) (e j) := by simp [diff]
  have hj (i) : (∏ j, diff (u ∘ e) i j) = ∏ j, diff u (e i) j := by
    simp only [h]
    exact Equiv.prod_comp e (diff u (e i))
  rw [eval_pairs,eval_pairs]
  simp only [hj]
  exact Equiv.prod_comp e (fun i => ∏ j, diff u i j)

private theorem pairs_nonzero (u : I → ℂ) : MvPolynomial.eval u pairs ≠ 0 ↔ Injective u := by
  rw [eval_pairs]
  simp only [Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const]
  constructor
  · intro h i j he
    by_contra hn
    exact h i j (by simp [diff,hn,he])
  intro h i j
  by_cases he : i = j
  · simp [diff,he]
  simp only [diff,if_neg he]
  exact sub_ne_zero.mpr (h.ne he)

theorem bad_finite [T2Space Ω] {f : Ω → ℂ} (hf : S.Controlled f)
    (t : punctured P) (hi : Injective (f ∘ S.list t)) :
    {s | ¬ Injective (f ∘ S.list s)}.Finite := by
  obtain ⟨q,hq⟩ := S.symmetric_polynomial hf pairs perm_pairs
  have ht := (pairs_nonzero _).mpr hi
  rw [← hq] at ht
  have h : q ≠ 0 := by intro he; simp [he] at ht
  refine ((q.roots.toFinset.finite_toSet).preimage Subtype.val_injective.injOn).subset ?_
  intro s hs
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots h).mpr
  change q.eval s.val = 0
  rw [hq]
  exact not_ne_iff.mp (mt (pairs_nonzero _).mp hs)

end Sheets

end
end ZilberPink.RiemannCover
