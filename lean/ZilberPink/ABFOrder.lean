import ZilberPink.QTAffineField

/-!
# One finite jet test detects a rank defect

The group has dimension h. Test degree h*d and order n,
with d=t^h and n=t*d. Under a rank defect, the sum of
the jet codimensions is at most d times the dimension
of the polynomial quotient.
-/

namespace ZilberPink.Coordinates.Jets

theorem exists_rank_test (h : ℕ) (C : ℝ) :
    ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ ∀ r q w : ℕ,
      d^h ≤ q → n*q ≤ w + n^(r+1) → (w : ℝ) ≤ C*(h*d : ℕ)*q → h ≤ r := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 0 (C*h+1))
  have ht' : 0 < t := Nat.cast_pos.mp ((le_max_left _ _).trans_lt ht)
  let d := t^h
  let n := t*d
  have hd : 0 < d := pow_pos ht' _
  have hn : 0 < n := Nat.mul_pos ht' hd
  refine ⟨d,n,hd,hn,fun r q w hq hl hu => ?_⟩
  by_contra! hr
  have hq' := (pow_pos hd _).trans_le hq
  have hb : n^(r+1) ≤ d*q := calc
    _ ≤ n^h := Nat.pow_le_pow_right hn hr
    _ = d*d^h := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hq
  have hm : t*d*q ≤ w + d*q := hl.trans (Nat.add_le_add_left hb w)
  have hm' : (t : ℝ)*d*q ≤ (w : ℝ) + d*q := by exact_mod_cast hm
  have he := mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt ht)
    (show 0 < (d : ℝ)*(q : ℝ) by positivity)
  rw [Nat.cast_mul] at hu
  linarith only [he,hu,hm']

end ZilberPink.Coordinates.Jets
