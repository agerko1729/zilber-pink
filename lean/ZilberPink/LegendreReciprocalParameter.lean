import ZilberPink.LegendreDeltaLines

/-!
# The two rational parameters of the reciprocal Legendre curve
-/

namespace ZilberPink.Legendre.Reciprocal

open Function Set Coordinates AffineLine
noncomputable section

def poles : Finset ℂ := {0,1,-1,1/2,2}

abbrev Line := Space poles

abbrev base : ModelObj := ⟨Line,2,model poles,smooth poles⟩

theorem algebraic_poles (z : ℂ) (h : z ∈ poles) : IsAlgebraic ℚ z := by
  simp only [poles,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact isAlgebraic_zero
  · exact isAlgebraic_one
  · exact isAlgebraic_one.neg
  · simpa using (isAlgebraic_algebraMap (A := ℂ) (1/2:ℚ))
  simpa using (isAlgebraic_algebraMap (A := ℂ) (2:ℚ))

theorem stable : base.M.StableOverAlgebraics := stable_of_algebraic algebraic_poles

def F (x : ℂ) := (2*x-1)/(x+1)

def G (x : ℂ) := (1+x)/(2-x)

variable {x : ℂ}

theorem avoids (h : x ∉ poles) : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ 1/2 ∧ x ≠ 2 := by
  simpa only [poles,Finset.mem_insert,Finset.mem_singleton,not_or] using h

theorem denom_F (h : x ∉ poles) : x+1 ≠ 0 := fun he =>
  (avoids h).2.2.1 (eq_neg_of_add_eq_zero_left he)

theorem denom_G (h : x ∉ poles) : 2-x ≠ 0 := sub_ne_zero.mpr (avoids h).2.2.2.2.symm

theorem F_mem (h : x ∉ poles) : F x ∉ poles := by
  intro he
  have ht := (div_eq_iff (denom_F h)).mp (show (2*x-1)/(x+1) = F x from rfl)
  simp only [poles,Finset.mem_insert,Finset.mem_singleton] at he
  obtain ⟨h₀,h₁,_,hh,h₂⟩ := avoids h
  rcases he with he | he | he | he | he <;> rw [he] at ht
  · apply hh; linear_combination ht/2
  · apply h₂; linear_combination ht
  · apply h₀; linear_combination ht/3
  · apply h₁; linear_combination 2*ht/3
  exact one_ne_zero (show (1:ℂ) = 0 by linear_combination -ht/3)

theorem G_mem (h : x ∉ poles) : G x ∉ poles := by
  intro he
  have ht := (div_eq_iff (denom_G h)).mp (show (1+x)/(2-x) = G x from rfl)
  simp only [poles,Finset.mem_insert,Finset.mem_singleton] at he
  obtain ⟨h₀,h₁,hn,hh,_⟩ := avoids h
  rcases he with he | he | he | he | he <;> rw [he] at ht
  · apply hn; linear_combination ht
  · apply hh; linear_combination ht/2
  · exact one_ne_zero (show (1:ℂ) = 0 by linear_combination ht/3)
  · apply h₀; linear_combination 2*ht/3
  apply h₁; linear_combination ht/3

theorem F_G (h : x ∉ poles) : F (G x) = x := by
  apply (div_eq_iff (denom_F (G_mem h))).mpr
  unfold G
  field_simp [denom_G h]
  ring

theorem G_F (h : x ∉ poles) : G (F x) = x := by
  apply (div_eq_iff (denom_G (F_mem h))).mpr
  unfold F
  field_simp [denom_F h]
  ring

end
end ZilberPink.Legendre.Reciprocal
