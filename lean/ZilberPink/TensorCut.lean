import ZilberPink.TensorLabel
import ZilberPink.TorusOperator
import ZilberPink.Interpolation

/-!
# The circle action on tensor powers

A subspace of matrices is stable under left multiplication by the
diagonal circle action precisely when it is stable under every
projection to rows of weight below a given threshold.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m : ℕ}

theorem pad_diagonal (s : Fin r → ℂ) :
    pad (Matrix.diagonal s) = Matrix.diagonal (fun i : Option (Fin r) => i.elim 1 s) := by
  ext i j
  cases i <;> cases j <;> simp [pad, Matrix.diagonal_apply]

theorem act_diagonal (m : ℕ) (s : Fin r → ℂ) :
    act m (Matrix.diagonal s) = Matrix.diagonal (fun i : Slot r m => ∏ k, (i k).elim 1 s) := by
  ext i j
  simp only [act, pad_diagonal, Matrix.diagonal_apply]
  by_cases h : i = j
  · simp [h]
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private theorem zpow_sum {t : ℂ} (ht : t ≠ 0) (b : Fin m → ℤ) (s : Finset (Fin m)) :
    t ^ (∑ k ∈ s, b k) = ∏ k ∈ s, t ^ b k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, zpow_add₀ ht, ih]

/-- On the unit circle the two Hodge indices contribute with
opposite signs. The trivial factor contributes zero. -/
theorem act_torusOperator (m : ℕ) (w : ℤ) (a : Fin r → ℤ) (B : Mat r)
    {t : ℂ} (ht : t ≠ 0) (hs : star t = t⁻¹) :
    act m (torusOperator w a B t) =
      act m B * Matrix.diagonal (fun i => t ^ label w a i) * act m B⁻¹ := by
  have he (i : Slot r m) :
      (∏ k, (i k).elim 1 (fun j => t ^ a j * (star t) ^ (w - a j))) = t ^ label w a i := by
    rw [label, zpow_sum ht]
    apply Finset.prod_congr rfl
    intro k _
    cases i k with
    | none => simp
    | some j =>
      change t ^ a j * (star t) ^ (w - a j) = t ^ (2 * a j - w)
      rw [hs, inv_zpow, ← zpow_neg, ← zpow_add₀ ht, show a j + -(w - a j) = 2 * a j - w by omega]
  simp only [torusOperator, act_mul, act_diagonal, he]

variable (w : ℤ) (a : Fin r → ℤ)

/-- Keep precisely the rows of weight strictly below the threshold. -/
def low (p : ℤ) (X : Square r m) : Square r m :=
  fun i j => if label w a i < p then X i j else 0

/-- Interpolation on the shifted weights expresses the cutoff as a
linear combination of circle operators. -/
theorem low_mem (U : Submodule ℂ (Square r m))
    (h : ∀ t : ℂ, t ≠ 0 → star t = t⁻¹ → ∀ X ∈ U, Matrix.diagonal (fun i => t ^ label w a i) * X ∈ U)
    (p : ℤ) (X : Square r m) (hX : X ∈ U) : low w a p X ∈ U := by
  let f := fun i : Slot r m => (label w a i - p).natAbs
  let b := Finset.univ.sup f
  obtain ⟨n, z, c, hz, he⟩ := torus_interpolation b
  let t := fun k => z k / star (z k)
  have ht (k : Fin n) : t k ≠ 0 := div_ne_zero (hz k) (by simpa using hz k)
  have hs (k : Fin n) : star (t k) = (t k)⁻¹ := by simp [t]
  have hi (i : Slot r m) :
      ∑ k, c k * t k ^ (label w a i - p) = if label w a i < p then 1 else 0 := by
    have hb : (label w a i - p).natAbs ≤ b := Finset.le_sup (f := f) (Finset.mem_univ i)
    simpa only [sub_neg] using he (label w a i - p) (by omega) (by omega)
  have heq : low w a p X =
      ∑ k, (c k * t k ^ (-p)) • (Matrix.diagonal (fun i => t k ^ label w a i) * X) := by
    ext i j
    have hc (k : Fin n) : c k * t k ^ (-p) * (t k ^ label w a i * X i j) =
        c k * t k ^ (label w a i - p) * X i j := by
      rw [sub_eq_add_neg, zpow_add₀ (ht k)]
      ring
    simp only [low, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
      hc, ← Finset.sum_mul, hi, ite_mul, one_mul, zero_mul]
  rw [heq]
  exact U.sum_mem (fun k _ => U.smul_mem _ (h (t k) (ht k) (hs k) X hX))

/-- Consecutive cutoffs isolate single weights, so any diagonal
multiplier depending only on the weight preserves the subspace. -/
theorem diagonal_mem_of_low (U : Submodule ℂ (Square r m))
    (h : ∀ p X, X ∈ U → low w a p X ∈ U) (s : ℤ → ℂ) (X : Square r m) (hX : X ∈ U) :
    Matrix.diagonal (fun i => s (label w a i)) * X ∈ U := by
  let I := Finset.univ.image (label (m := m) w a)
  have heq : Matrix.diagonal (fun i => s (label w a i)) * X =
      ∑ p ∈ I, s p • (low w a (p + 1) X - low w a p X) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, low]
    rw [Finset.sum_eq_single (label w a i)]
    · simp
    · intro p _ hp
      have he : (label w a i < p + 1) = (label w a i < p) := propext (by omega)
      simp only [he, sub_self, mul_zero]
    · exact fun h' => (h' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
  rw [heq]
  exact U.sum_mem (fun p _ => U.smul_mem _ (U.sub_mem (h (p + 1) X hX) (h p X hX)))

theorem low_mem_iff (U : Submodule ℂ (Square r m)) :
    (∀ p X, X ∈ U → low w a p X ∈ U) ↔
      (∀ t : ℂ, t ≠ 0 → star t = t⁻¹ → ∀ X ∈ U,
        Matrix.diagonal (fun i => t ^ label w a i) * X ∈ U) :=
  ⟨fun h t _ _ => diagonal_mem_of_low w a U h (fun p => t ^ p), low_mem w a U⟩

end ZilberPink.Coordinates.Tensor
