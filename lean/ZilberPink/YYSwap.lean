import ZilberPink.YYBalance

/-!
# The conditional law in the ideal swap experiment

With the entire original external label fixed, the transformed upper
reading remains balanced, for either sign of the shear.
-/

namespace ZilberPink.Entropy
noncomputable section

variable {Ω Y : Type*} [Fintype Ω]

private theorem mass_first (x : Ω) : mass (Prod.fst : Ω × Ω → Ω) x = Fintype.card Ω := by
  classical
  rw [mass_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  simp

private theorem mass_permuted (L : Ω → Ω ≃ Ω) (f : Ω → Y) (x : Ω) (y : Y) :
    mass (fun p : Ω × Ω => (p.1, f (L p.1 p.2))) (x,y) = mass f y := by
  classical
  rw [mass_eq_sum, Fintype.sum_prod_type, ← mass_equiv (L x), mass_eq_sum]
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro v _
    by_cases h : f (L x v) = y <;> simp [h]
  · intro z _ hz
    simp [hz]
  · simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t s : ℕ}

abbrev Register (ι : Type*) (t s : ℕ) := ι → Label t s

def swapReading (neg : Bool) (p : Register ι t s × Register ι t s) :=
  upperLabels (if neg then p.1 - p.2 else p.1 + p.2)

theorem swap_balance (neg : Bool) (x : Register ι t s) (y : ι → ZMod (2^s)) :
    mass (fun p => (p.1, swapReading neg p)) (x,y) /
      mass (Prod.fst : Register ι t s × Register ι t s → Register ι t s) x =
        (((2 : ℝ)^s)^Fintype.card ι)⁻¹ := by
  rw [mass_first, ← balance_upperLabels (t := t) y]
  congr 1
  cases neg
  · exact mass_permuted (fun z => Equiv.addLeft z) upperLabels x y
  · exact mass_permuted (fun z => Equiv.subLeft z) upperLabels x y

theorem swap_entropy (ι : Type*) [Fintype ι] [DecidableEq ι] (t s : ℕ) (neg : Bool) :
    uniformConditional Prod.fst (swapReading (ι := ι) (t := t) (s := s) neg) =
      Fintype.card ι * (s : ℝ) * Real.log 2 := by
  have hc : (Fintype.card (Register ι t s × Register ι t s) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [uniformConditional, swap_balance, Real.log_inv, neg_neg, Real.log_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc, mul_assoc]

end
end ZilberPink.Entropy
