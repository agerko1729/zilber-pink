import ZilberPink.ArithmeticFlagBound

/-!
# Degree and number of integral flag equations

The numerators in the inverse tensor action have one padded
minor per slot. For the orbit rank condition, choose an
integral Lie basis of length at most the dimension of the
matrix space and use minors of the filtered projection.
The bounds here are independent of the basis coefficients,
the weight labels, the rank threshold and the frame.
-/

namespace ZilberPink.Coordinates

open MvPolynomial

variable {r m k : ℕ}

private abbrev IP (r : ℕ) := MvPolynomial (Fin r × Fin r) ℤ

private noncomputable abbrev vars (r : ℕ) := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ

private theorem degree_prod {I : Type} [Fintype I] {f : I → IP r} {d : ℕ}
    (h : ∀ i, (f i).totalDegree ≤ d) : (∏ i, f i).totalDegree ≤ Fintype.card I * d := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ : I, d := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem degree_det {n d : ℕ} {A : Matrix (Fin n) (Fin n) (IP r)}
    (h : ∀ i j, (A i j).totalDegree ≤ d) : A.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  have hp : (∏ i, A (σ i) i).totalDegree ≤ n * d := by
    simpa only [Fintype.card_fin] using degree_prod (fun i => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using hp
  · simpa [he, Units.smul_def, totalDegree_neg] using hp

private theorem degree_vars (i j : Fin r) : (vars r i j).totalDegree ≤ 1 := by
  simp [vars, Matrix.mvPolynomialX_apply]

private theorem degree_adjugate (i j : Fin r) : ((vars r).adjugate i j).totalDegree ≤ r := by
  rw [Matrix.adjugate_apply]
  suffices h : ∀ s t, (((vars r).updateRow j (Pi.single i 1)) s t).totalDegree ≤ 1 by
    simpa only [mul_one] using degree_det h
  intro s t
  by_cases hs : s = j
  · subst s
    rw [Matrix.updateRow_self]
    by_cases ht : t = i
    · subst t
      rw [Pi.single_eq_same, totalDegree_one]
      exact Nat.zero_le _
    · rw [Pi.single_eq_of_ne ht, totalDegree_zero]
      exact Nat.zero_le _
  · rw [Matrix.updateRow_ne hs]
    exact degree_vars _ _

namespace Tensor

private noncomputable def padPoly : Option (Fin r) → Option (Fin r) → IP r
  | none, none => (vars r).det
  | some i, some j => (vars r).adjugate i j
  | _, _ => 0

private theorem degree_padPoly (i j : Option (Fin r)) : (padPoly i j).totalDegree ≤ r := by
  cases i <;> cases j
  · simpa only [padPoly, mul_one] using degree_det (degree_vars (r := r))
  · simp [padPoly]
  · simp [padPoly]
  · exact degree_adjugate _ _

theorem degree_tensorNumerator (v : Word r m k → ℤ) (s : Word r m k) :
    (tensorNumerator v s).totalDegree ≤ k * (m * r) := by
  unfold tensorNumerator
  apply totalDegree_finsetSum_le
  intro t _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, add_zero]
  refine (degree_prod (d := m * r) ?_).trans_eq (by rw [Fintype.card_fin])
  intro i
  change (if (s i).2 = (t i).2 then ∏ j, padPoly ((s i).1 j) ((t i).1 j) else 0).totalDegree ≤ _
  split
  · simpa only [Fintype.card_fin] using degree_prod (fun j => degree_padPoly ((s i).1 j) ((t i).1 j))
  · simp

theorem card_word : Fintype.card (Word r m k) = ((r + 1) ^ m * (r + 1) ^ m) ^ k := by
  simp [Word, Slot]

theorem bounded_integral_weight_equations {v : Word r m k → ℂ} (hv : IntegralVec v)
    (w : ℤ) (a : Fin r → ℤ) (b : ℤ) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ),
      E.card ≤ ((r + 1) ^ m * (r + 1) ^ m) ^ k ∧ (∀ p ∈ E, p.totalDegree ≤ k * (m * r)) ∧
      ∀ B : Mat r, B.det ≠ 0 →
      ((∀ s, weight w a s < b → (rho m k B⁻¹).mulVec v s = 0) ↔
        ∀ p ∈ E, eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  classical
  choose u hu using hv
  let S := Finset.univ.filter (fun s : Word r m k => weight w a s < b)
  refine ⟨S.image (tensorNumerator u), ?_, ?_, fun B hB => ?_⟩
  · exact Finset.card_image_le.trans ((Finset.card_le_univ S).trans_eq card_word)
  · intro p hp
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
    exact degree_tensorNumerator _ _
  · have he : (fun s => (u s : ℂ)) = v := funext hu
    simp only [Finset.forall_mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      eval_tensorNumerator _ _ hB, he, mul_eq_zero, or_iff_right (pow_ne_zero _ hB)]

end Tensor

private theorem degree_conjugate (T : Matrix (Fin r) (Fin r) ℤ) (i j : Fin r) :
    (((vars r).adjugate * T.map (C : ℤ →+* IP r) * vars r) i j).totalDegree ≤ r + 1 := by
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro l _
  apply (totalDegree_mul ..).trans
  refine Nat.add_le_add ?_ (degree_vars l j)
  rw [Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_mul ..).trans
  simpa only [Matrix.map_apply, totalDegree_C, add_zero] using degree_adjugate i k

theorem degree_filteredRankEquations {l : ℕ} (a : Fin r → ℤ)
    (T : Fin l → Matrix (Fin r) (Fin r) ℤ) (n : ℤ)
    {p : MvPolynomial (Fin r × Fin r) ℤ} (hp : p ∈ filteredRankEquations a T n) :
    p.totalDegree ≤ (n + 1).toNat * (r + 1) := by
  classical
  letI : DecidableEq ℤ := Classical.decEq _
  obtain ⟨⟨s, t⟩, _, rfl⟩ := Finset.mem_image.mp hp
  apply degree_det
  intro i j
  exact degree_conjugate (T (t j)) (s i).val.1 (s i).val.2

theorem card_filteredRankEquations {l : ℕ} (a : Fin r → ℤ)
    (T : Fin l → Matrix (Fin r) (Fin r) ℤ) (n : ℤ) :
    (filteredRankEquations a T n).card ≤ (r * r * l) ^ (n + 1).toNat := by
  classical
  letI : DecidableEq ℤ := Classical.decEq _
  unfold filteredRankEquations
  apply Finset.card_image_le.trans
  have h : (lowerEntries a).card ≤ r * r := by simpa using Finset.card_le_univ (lowerEntries a)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right l h) _

end ZilberPink.Coordinates
