import ZilberPink.ABJClear

/-!
# A common denominator for torus parameters

Interpolate each invertible parameter linearly and
take its inverse only off the denominator divisor.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

variable {ι : Type} [Fintype ι]

def torusCurve (Q : ι → Polynomial ℂ) (t : ℂ) (i : ι × Bool) : ℂ :=
  if i.2 then ((Q i.1).eval t)⁻¹ else (Q i.1).eval t

theorem curveBound_torus (Q : ι → Polynomial ℂ) (hQ : ∀ i, (Q i).natDegree ≤ 1) :
    CurveBound (∏ i, Q i) (Fintype.card ι+1) (torusCurve Q) := by
  classical
  let D := ∏ i, Q i
  have hdeg (s : Finset ι) : (∏ i ∈ s, Q i).natDegree ≤ Fintype.card ι := calc
    _ ≤ ∑ i ∈ s, (Q i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum fun i _ => hQ i
    _ ≤ _ := by simpa using s.card_le_univ
  have hd : D.natDegree ≤ Fintype.card ι := hdeg Finset.univ
  refine ⟨hd.trans (Nat.le_succ _),?_⟩
  rintro ⟨i,_|_⟩
  · refine ⟨Q i * D,Polynomial.natDegree_mul_le.trans ?_,fun t _ => Polynomial.eval_mul ..⟩
    exact (Nat.add_le_add (hQ i) hd).trans_eq (Nat.add_comm ..)
  let P := ∏ j ∈ Finset.univ.erase i, Q j
  have he : D = Q i * P := (Finset.mul_prod_erase _ Q (Finset.mem_univ i)).symm
  refine ⟨P,(hdeg _).trans (Nat.le_succ _),fun t ht => ?_⟩
  change D.eval t ≠ 0 at ht
  rw [he,Polynomial.eval_mul] at ht
  change P.eval t = ((Q i).eval t)⁻¹ * D.eval t
  rw [he,Polynomial.eval_mul,inv_mul_cancel_left₀ (left_ne_zero_of_mul ht)]

def linearPath (x y : ℂ) : Polynomial ℂ := Polynomial.C x + Polynomial.C (y-x) * Polynomial.X

theorem degree_linearPath (x y : ℂ) : (linearPath x y).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

@[simp] theorem linearPath_zero (x y : ℂ) : (linearPath x y).eval 0 = x := by
  simp [linearPath]

@[simp] theorem linearPath_one (x y : ℂ) : (linearPath x y).eval 1 = y := by
  simp [linearPath]

end
end ZilberPink.Coordinates.Jets
