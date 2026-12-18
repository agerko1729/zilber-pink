import ZilberPink.IntegralFlags
import ZilberPink.RankThreeFlag

/-!
# Isotropy equations on filtration frames in low rank

Columns whose indices sum to more than the weight pair to
zero, even for a frame displaying only the filtration. In
rank three the linearized isotropy equations leave at most
one degree of freedom among strictly lowering matrices.
-/

namespace ZilberPink.Coordinates.LowerGauge

open Module

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {C : Mat r}

theorem gram_mul (Q : Matrix (Fin r) (Fin r) ℚ) (C S : Mat r) :
    gram Q (C * S) = S.transpose * gram Q C * S := by
  simp only [gram, Matrix.transpose_mul, mul_assoc]

theorem gram_zero_high (hC : C ∈ polarizedFrames w a Q) {i j : Fin r}
    (h : w < a i + a j) : gram Q C i j = 0 := by
  obtain ⟨_, B, hB, he⟩ := hC
  let S := B⁻¹ * C
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  have hs (k l : Fin r) (hk : a k < a l) : S k l = 0 :=
    (mem_step_iff a B hu _ _).mp ((he _).subset (column_mem_step a C l)) k hk.not_ge
  have hc : C = B * S := by simp only [S, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
  rw [hc, gram_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a k < a j
  · rw [hs k j hk, mul_zero]
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : a l < a i
  · rw [Matrix.transpose_apply, hs l i hl, zero_mul]
  rw [gram_zero hB (by omega : a l + a k ≠ w), mul_zero]

private theorem bound_by_entries (L : Submodule ℂ (Mat r)) (P : Mat r) (F : Finset (Fin r × Fin r))
    (hz : ∀ U ∈ L, (∀ i j, (i, j) ∈ F → (P * U) i j = 0) → U = 0) :
    finrank ℂ L ≤ F.card := by
  let f : Mat r →ₗ[ℂ] (F → ℂ) :=
    { toFun := fun U ij => (P * U) ij.val.1 ij.val.2
      map_add' := by intro U V; funext ij; simp [mul_add]
      map_smul' := by intro c U; funext ij; simp }
  have hi : Function.Injective (f.comp L.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro U h
    exact Subtype.ext (hz _ U.property (fun i j hij => congrFun h ⟨(i, j), hij⟩))
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

theorem finrank_lower_tangent_le_one (hC : Polarized w a Q C) (hr : r ≤ 3)
    (L : Submodule ℂ (Mat r)) (hl : ∀ U ∈ L, ∀ i j, a j ≤ a i → U i j = 0)
    (hh : ∀ U ∈ L, ∀ i j, w < a i + a j →
      (gram Q C * U + U.transpose * gram Q C) i j = 0) : finrank ℂ L ≤ 1 := by
  by_cases h₃ : r = 3
  swap
  · have hb : (lowerEntries a).card ≤ 1 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · exact Finset.card_le_one.mpr fun ij _ => Fin.elim0 ij.1
      · exact Finset.card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
      · exact lowerEntries_two a
    refine (bound_by_entries L 1 (lowerEntries a) ?_).trans hb
    intro U hU hz
    ext i j
    by_cases h : a j ≤ a i
    · exact hl U hU i j h
    simpa only [one_mul, Matrix.zero_apply] using
      hz i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
  subst r
  have hQ : (Q.map (algebraMap ℚ ℂ)).transpose = Q.map (algebraMap ℚ ℂ) :=
    congrArg (fun P => P.map (algebraMap ℚ ℂ)) hC.symmetric_three
  have hG : (gram Q C).transpose = gram Q C := by
    simp only [gram, Matrix.transpose_mul, Matrix.transpose_transpose, hQ, mul_assoc]
  refine (bound_by_entries L (gram Q C) (highPairs w a) ?_).trans (highPairs_three hC)
  intro U hU hz
  have hn (i j : Fin 3) (h : w < a i + a j) : (gram Q C * U) i j = 0 := by
    have he := hh U hU i j h
    have ht : U.transpose * gram Q C = (gram Q C * U).transpose := by rw [Matrix.transpose_mul, hG]
    rw [ht, Matrix.add_apply, Matrix.transpose_apply] at he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hz i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h⟩)
    · rw [← two_mul] at he
      exact (mul_eq_zero.mp he).resolve_left two_ne_zero
    · have h' : w < a j + a i := by rwa [add_comm]
      rwa [hz j i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, h'⟩), add_zero] at he
  ext i j
  rcases lt_or_ge (a i) (a j) with h | h
  · exact lower_zero_of_gram hC U hn h
  · exact hl U hU i j h

end ZilberPink.Coordinates.LowerGauge
