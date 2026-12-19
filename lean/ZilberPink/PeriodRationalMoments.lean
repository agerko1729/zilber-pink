import ZilberPink.MomentAlgebra
import ZilberPink.PeriodRationalSums

/-!
# Finite sets determined by polynomial sums

Cardinality is the moment of the constant polynomial.
Bounded mixed moments identify each point of a finite set.
-/

namespace ZilberPink.AffineTest

open MvPolynomial Coordinates ComplexGerms

variable {n B : ℕ}

noncomputable def term (b : Fin n → Fin (B+1)) : Poly (Fin n) :=
  ∏ j, X j ^ (b j).val

noncomputable def moments (B : ℕ) (S : Finset (Vec n)) (b : Fin n → Fin (B+1)) : ℂ :=
  ∑ y ∈ S, eval y (term b)

private theorem moments_apply (S : Finset (Vec n)) (b : Fin n → Fin (B+1)) :
    moments B S b = ∑ y : S, ∏ j, y.val j ^ (b j).val := by
  simp only [moments,term,map_prod,map_pow,eval_X]
  exact (Finset.sum_coe_sort S _).symm

theorem eq_of_moments {S T : Finset (Vec n)} (hS : S.card ≤ B)
    (h : moments B S = moments B T) : S = T := by
  classical
  have he : S.card = T.card := by
    have ht := congrFun h (fun _ => 0)
    simpa [moments,term] using ht
  let e : S ≃ T := Fintype.equivOfCardEq (by simpa using he)
  let X := fun (i : S) (v : Bool) => if v then (e i).val else i.val
  have hm (b : Fin n → Fin (Fintype.card S + 1)) :
      (∑ i, ∏ j, X i false j ^ (b j).val) = ∑ i, ∏ j, X i true j ^ (b j).val := by
    have hn : Fintype.card S + 1 ≤ B + 1 := by simpa using hS
    let a := fun i => Fin.castLE hn (b i)
    have ht := congrFun h a
    rw [moments_apply,moments_apply,← Equiv.sum_comp e] at ht
    exact ht
  refine Finset.eq_of_subset_of_card_le ?_ he.ge
  intro y hy
  obtain ⟨j,hj⟩ := MomentAlgebra.exists_eq_of_moments (X := X) hm ⟨y,hy⟩
  change (e j).val = y at hj
  exact hj ▸ (e j).property

end ZilberPink.AffineTest
