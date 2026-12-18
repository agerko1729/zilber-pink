import ZilberPink.CoeffBound
import ZilberPink.BoundedFlagEquations

/-!
# Coefficients of the tensor and filtered rank equations

Tensor numerators are linear in the integral detector.
Filtered rank minors have degree at most the square of the
lattice rank in the entries of the supplied Lie basis.
-/

namespace ZilberPink.Coordinates

open MvPolynomial

variable {r m k : ℕ} {H : ℝ}

private abbrev IP (r : ℕ) := MvPolynomial (Fin r × Fin r) ℤ

private noncomputable abbrev vars (r : ℕ) := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ

private theorem vars_bound (i j : Fin r) : CoeffBound (vars r i j) 1 := CoeffBound.var (i, j)

private theorem adjugate_bound (i j : Fin r) : CoeffBound ((vars r).adjugate i j) r.factorial := by
  rw [Matrix.adjugate_apply]
  suffices h : ∀ s t, CoeffBound (((vars r).updateRow j (Pi.single i 1)) s t) 1 by
    simpa only [one_pow, mul_one] using CoeffBound.det h
  intro s t
  by_cases hs : s = j
  · subst s
    rw [Matrix.updateRow_self]
    by_cases ht : t = i
    · subst t
      rw [Pi.single_eq_same]
      exact CoeffBound.one
    · rw [Pi.single_eq_of_ne ht]
      exact CoeffBound.zero zero_le_one
  · rw [Matrix.updateRow_ne hs]
    exact vars_bound _ _

namespace Tensor

private noncomputable def padPoly : Option (Fin r) → Option (Fin r) → IP r
  | none, none => (vars r).det
  | some i, some j => (vars r).adjugate i j
  | _, _ => 0

private theorem pad_bound (i j : Option (Fin r)) : CoeffBound (padPoly i j) r.factorial := by
  cases i <;> cases j
  · simpa only [padPoly, one_pow, mul_one] using CoeffBound.det (vars_bound (r := r))
  · exact CoeffBound.zero (Nat.cast_nonneg _)
  · exact CoeffBound.zero (Nat.cast_nonneg _)
  · exact adjugate_bound _ _

def tensorFactor (r m k : ℕ) : ℕ :=
  ((r + 1) ^ m * (r + 1) ^ m) ^ k * (r.factorial ^ m) ^ k

theorem tensorFactor_mono {u v : ℕ} (hm : u ≤ m) (hk : v ≤ k) :
    tensorFactor r u v ≤ tensorFactor r m k := by
  have h₁ : (r + 1) ^ u ≤ (r + 1) ^ m := Nat.pow_le_pow_right (by omega) hm
  have h₂ : r.factorial ^ u ≤ r.factorial ^ m := Nat.pow_le_pow_right (Nat.factorial_pos _) hm
  exact Nat.mul_le_mul
    ((Nat.pow_le_pow_left (Nat.mul_le_mul h₁ h₁) _).trans (Nat.pow_le_pow_right (by positivity) hk))
    ((Nat.pow_le_pow_left h₂ _).trans (Nat.pow_le_pow_right (pow_pos (Nat.factorial_pos _) _) hk))

theorem tensorNumerator_bound {v : Word r m k → ℤ} (hv : ∀ s, ‖(v s : ℂ)‖ ≤ H)
    (s : Word r m k) : CoeffBound (tensorNumerator v s) (tensorFactor r m k * H) := by
  let A := fun (t : Word r m k) (i : Fin k) =>
    if (s i).2 = (t i).2 then ∏ j, padPoly ((s i).1 j) ((t i).1 j) else 0
  have hA (t i) : CoeffBound (A t i) ((r.factorial : ℝ) ^ m) := by
    unfold A
    split
    · simpa only [Fintype.card_fin] using CoeffBound.prod (fun j => pad_bound ((s i).1 j) ((t i).1 j))
    · exact CoeffBound.zero (by positivity)
  have hB (t) : CoeffBound ((∏ i, A t i) * C (v t)) (((r.factorial : ℝ) ^ m) ^ k * H) := by
    simpa only [Fintype.card_fin] using (CoeffBound.prod (hA t)).mul (CoeffBound.const (hv t))
  change CoeffBound (∑ t, (∏ i, A t i) * C (v t)) _
  simpa only [card_word, tensorFactor, Nat.cast_mul, Nat.cast_pow, mul_assoc] using CoeffBound.sum hB

end Tensor

def rankFactor (r : ℕ) : ℕ := (r * r).factorial * (r * r * r.factorial + 1) ^ (r * r)

private theorem conjugate_bound {T : Matrix (Fin r) (Fin r) ℤ}
    (hT : ∀ i j, ‖(T i j : ℂ)‖ ≤ H) (i j : Fin r) :
    CoeffBound (((vars r).adjugate * T.map (C : ℤ →+* IP r) * vars r) i j)
      ((r * r * r.factorial : ℕ) * H) := by
  have h (l : Fin r) :
      CoeffBound (((vars r).adjugate * T.map (C : ℤ →+* IP r)) i l) (r * (r.factorial * H)) := by
    rw [Matrix.mul_apply]
    simpa only [Matrix.map_apply, Fintype.card_fin] using
      CoeffBound.sum (fun s => (adjugate_bound i s).mul (CoeffBound.const (hT s l)))
  rw [Matrix.mul_apply]
  simpa only [mul_one, Fintype.card_fin, Nat.cast_mul, mul_assoc] using
    CoeffBound.sum (fun l => (h l).mul (vars_bound l j))

theorem filteredRankEquations_bound {l : ℕ} (a : Fin r → ℤ)
    {T : Fin l → Matrix (Fin r) (Fin r) ℤ} (hT : ∀ i j k, ‖(T i j k : ℂ)‖ ≤ H) (hH : 1 ≤ H)
    {n : ℤ} (hn : (n + 1).toNat ≤ r * r)
    {p : MvPolynomial (Fin r × Fin r) ℤ} (hp : p ∈ filteredRankEquations a T n) :
    CoeffBound p (rankFactor r * H ^ (r * r)) := by
  classical
  letI : DecidableEq ℤ := Classical.decEq _
  let b := (↑(r * r * r.factorial + 1) : ℝ) * H
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ r * r * r.factorial + 1 by omega)) hH
  have ht : (↑(r * r * r.factorial) : ℝ) * H ≤ b :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (zero_le_one.trans hH)
  obtain ⟨⟨s, t⟩, _, rfl⟩ := Finset.mem_image.mp hp
  apply CoeffBound.mono (b := (n + 1).toNat.factorial * b ^ (n + 1).toNat)
  · apply CoeffBound.det
    intro i j
    exact (conjugate_bound (hT (t j)) (s i).val.1 (s i).val.2).mono ht
  · calc
      _ ≤ (r * r).factorial * b ^ (r * r) :=
        mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hn)) (pow_le_pow_right₀ hb hn)
          (pow_nonneg (zero_le_one.trans hb) _) (Nat.cast_nonneg _)
      _ = _ := by simp only [b, rankFactor, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc]

end ZilberPink.Coordinates
