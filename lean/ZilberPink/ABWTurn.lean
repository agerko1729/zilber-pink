import ZilberPink.ABWBezout
import ZilberPink.ABWFrame

/-!
# A bounded two-coordinate basis change

The change on rows is contragredient to the change
on vectors. All other coordinates are unchanged.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

theorem height_add (f g : ZVec q) : height (f+g) ≤ height f + height g := by
  unfold height
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Int.natAbs_add_le _ _

def Turn.mix (T : Turn) (B : Fin q → ZVec q) (i j k : Fin q) : ZVec q :=
  if k = i then T.a • B i + T.b • B j else if k = j then T.c • B i + T.d • B j else B k

theorem Turn.mix_bound (T : Turn) (B : Fin q → ZVec q) (i j : Fin q) :
    ShortRows.size (T.mix B i j) ≤ q * (1+T.size) * ShortRows.size B := by
  have h (a b : ℤ) (hh : a.natAbs + b.natAbs ≤ 1+T.size) :
      height (a • B i + b • B j) ≤ (1+T.size) * ShortRows.size B := by
    refine (height_add _ _).trans ?_
    rw [height_smul,height_smul]
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (height_le_size B i)) (Nat.mul_le_mul_left _ (height_le_size B j))).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ hh
  calc
    _ ≤ ∑ _ : Fin q, (1+T.size) * ShortRows.size B := by
      refine Finset.sum_le_sum fun k _ => ?_
      unfold mix
      split
      · exact h _ _ (by unfold Turn.size; omega)
      split
      · exact h _ _ (by unfold Turn.size; omega)
      exact (height_le_size B k).trans (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by simp [mul_assoc]

namespace Frame

variable (F : Frame q) (T : Turn) {i j : Fin q} (hij : i ≠ j)

def turn : Frame q where
  vec := T.dual.mix F.vec i j
  cov := T.mix F.cov i j
  pairing u v := by
    have he := T.det
    have hji := Ne.symm hij
    by_cases hui : u = i <;> by_cases huj : u = j <;>
      by_cases hvi : v = i <;> by_cases hvj : v = j <;>
      simp_all [-zsmul_eq_mul,Turn.mix,Turn.dual,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,F.pairing,eq_comm] <;>
      first | linear_combination -he | linear_combination he | ring

theorem weight_turn : (F.turn T hij).weight ≤ q * (1+T.size) * F.weight := by
  unfold weight
  rw [mul_add]
  exact Nat.add_le_add (by simpa only [Turn.size_dual] using T.dual.mix_bound F.vec i j) (T.mix_bound F.cov i j)

theorem vec_turn {k : Fin q} (hi : k ≠ i) (hj : k ≠ j) : (F.turn T hij).vec k = F.vec k := by
  simp [turn,Turn.mix,hi,hj]

theorem cov_turn {k : Fin q} (hi : k ≠ i) (hj : k ≠ j) : (F.turn T hij).cov k = F.cov k := by
  simp [turn,Turn.mix,hi,hj]

theorem dot_turn_left (v : ZVec q) : dotProduct ((F.turn T hij).cov i) v =
    T.a * dotProduct (F.cov i) v + T.b * dotProduct (F.cov j) v := by
  simp only [turn,Turn.mix,↓reduceIte,add_dotProduct,smul_dotProduct,smul_eq_mul]

theorem dot_turn_right (v : ZVec q) : dotProduct ((F.turn T hij).cov j) v =
    T.c * dotProduct (F.cov i) v + T.d * dotProduct (F.cov j) v := by
  simp only [turn,Turn.mix,if_neg hij.symm,↓reduceIte,add_dotProduct,smul_dotProduct,smul_eq_mul]

end Frame

end ShortRows

end
end ZilberPink.DyadicOrbit
