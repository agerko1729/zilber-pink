import ZilberPink.CMHeightGrade

/-!
# Clearing coordinate denominators in a Lie direction

An entry may have its own positive denominator. Their product
gives a common denominator, with a loss depending on rank alone.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section

variable {r b : ℕ}

def Entry (z : ℂ) (b : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ b ∧ IntSquare ((d:ℂ)*z) ∧ ‖(d:ℂ)*z‖ ≤ b

theorem Entry.zero (h : 1 ≤ b) : Entry 0 b := ⟨1,zero_lt_one,h,⟨0,by simp⟩,by simp⟩

theorem Entry.mono {z : ℂ} {c : ℕ} (h : Entry z b) (hc : b ≤ c) : Entry z c := by
  obtain ⟨d,hd,hb,hi,hh⟩ := h
  exact ⟨d,hd,hb.trans hc,hi,hh.trans (Nat.cast_le.mpr hc)⟩

theorem entry_of_cost {T : Mat r} (h : GradeCost T b) (i j) : Entry (T i j) b := by
  obtain ⟨D,hd,he,hh⟩ := h
  exact ⟨D,hd,he,hh i j⟩

theorem cost_of_entries {T : Mat r} (hb : 1 ≤ b) (h : ∀ i j, Entry (T i j) b) :
    GradeCost T (b^(r*r+1)) := by
  classical
  choose d hd hle hs hh using fun p : Fin r × Fin r => h p.1 p.2
  let D := ∏ p, d p
  have hD : 0 < D := Finset.prod_pos fun i _ => hd i
  have hc : D ≤ b^(r*r) := by
    calc
      D ≤ ∏ _ : Fin r × Fin r, b := Finset.prod_le_prod' fun p _ => hle p
      _ = _ := by simp
  refine ⟨D,hD,hc.trans (Nat.pow_le_pow_right hb (by omega)),fun i j => ?_⟩
  obtain ⟨t,ht⟩ : ∃ t, D = d (i,j)*t := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have ht' : t ≤ b^(r*r) := by rw [ht] at hc; exact (Nat.le_mul_of_pos_left t (hd _)).trans hc
  rw [ht,Nat.cast_mul,mul_comm (d (i,j):ℂ),mul_assoc]
  refine ⟨(show IntSquare (t:ℂ) by simpa using IntSquare.intCast (t:ℤ)).mul (hs (i,j)),?_⟩
  rw [norm_mul,Complex.norm_natCast,pow_succ,Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr ht') (hh (i,j)) (norm_nonneg _) (Nat.cast_nonneg _)

def smallSpan (L : Submodule ℂ (Mat r)) (b : ℕ) : Submodule ℂ (Mat r) :=
  Submodule.span ℂ ((fun T => T.map (Int.castRingHom ℂ)) '' smallIntegral L (b:ℝ))

theorem mem_smallSpan (L : Submodule ℂ (Mat r)) (hL : ∀ (σ : ℂ ≃+* ℂ) X, X ∈ L → X.map σ ∈ L)
    {T : Mat r} (ht : T ∈ L) (hb : 1 ≤ b) (h : ∀ i j, Entry (T i j) b) :
    T ∈ smallSpan L (b^((r*r+1)*2)) := by
  obtain ⟨d,hd,_,hh⟩ := cost_of_entries hb h
  apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr hd.ne' : (d:ℂ) ≠ 0)).mp
  unfold smallSpan
  rw [pow_mul,Nat.cast_pow]
  exact mem_span_smallIntegral L _ hL (L.smul_mem _ ht) (fun i j => (hh i j).1) (fun i j => (hh i j).2)

end
end ZilberPink.Legendre.IsogenyHeight
