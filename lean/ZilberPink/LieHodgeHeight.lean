import ZilberPink.HodgeBasisHeight
import ZilberPink.HodgeKernel

/-!
# Bounding the Hodge basis cost by the size of Lie generators

The marking is fixed. The constants depend only on the rank
and the tensor format. They are independent of the number
of generators, the Hodge labels and the polarization.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {I : Type}

private theorem basisBound_of_lie_span (hB : Polarized w a Q B) (m k : ℕ) (p : ℤ)
    (T : I → Matrix (Fin r) (Fin r) ℤ)
    (hs : Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ))) =
      lieSpace (rational_pointGroup w a B hB.basis))
    {H : ℝ} (hH : 0 ≤ H) (hT : ∀ i s t, ‖(T i s t : ℂ)‖ ≤ H)
    {L : ℕ} (hL : ((1 + 2 * Fintype.card (Word r m k)) * (1 + (1 + hodgeMatrixFactor r m k * H))) ^
      (3 ^ Fintype.card (Word r m k) : ℕ) ≤ (L : ℝ)) :
    BasisBound (hodgeVectors w a B m k p) L := by
  obtain ⟨J, A, hA, he⟩ := exists_integral_hodge_kernel hB m k p T hs hH hT
  obtain ⟨b, v, hv, hh⟩ := IntegerKernel.bounded_basis A (1 + hodgeMatrixFactor r m k * H)
    (by positivity) (by simpa only [Complex.norm_intCast] using hA)
  let K := IntegerKernel.kernel A
  refine ⟨_, K.subtype ∘ b, b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective),
    fun i => ?_, fun i s => ?_, fun u hu => ?_⟩
  · exact (he _).mpr ⟨fun j => ⟨v i j, (hv i j).symm⟩, (b i).property⟩
  · change ‖(b i).val s‖ ≤ _
    rw [hv, Complex.norm_intCast]
    exact (hh i s).trans hL
  · rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    exact ((he _).mp hu).2

private theorem card_word_mono {m j k : ℕ} (h : j ≤ k) :
    Fintype.card (Word r m j) ≤ Fintype.card (Word r m k) := by
  simp only [card_word]
  exact Nat.pow_le_pow_right (by positivity) h

theorem hodgeMatrixFactor_mono {m j k : ℕ} (h : j ≤ k) :
    hodgeMatrixFactor r m j ≤ hodgeMatrixFactor r m k :=
  Nat.mul_le_mul (Nat.add_le_add_left (card_word_mono h) 1)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))

/-- A single bound for every total weight and every tensor level
up to `k`. The integral family may have redundant generators. -/
theorem uniform_basisHeight_of_lie_span (r m k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}
        (hB : Polarized w a Q B) {I : Type} (T : I → Matrix (Fin r) (Fin r) ℤ),
        Submodule.span ℂ (range (fun i => (T i).map (Int.castRingHom ℂ))) =
          lieSpace (rational_pointGroup w a B hB.basis) →
        ∀ H : ℝ, 0 ≤ H → (∀ i s t, ‖(T i s t : ℂ)‖ ≤ H) →
          (basisHeight w a B m k : ℝ) ≤ C * (1 + H) ^ N := by
  let D := Fintype.card (Word r m k)
  let M : ℝ := hodgeMatrixFactor r m k
  let C : ℝ := (1 + 2 * D) * (2 + M)
  let N := 3 ^ D
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (by linarith)
  refine ⟨2 + C ^ N, N, by positivity, ?_⟩
  intro w a B Q hB I T hs H hH hT
  have h1 : 1 ≤ 1 + H := le_add_of_nonneg_right hH
  let R := (C * (1 + H)) ^ N
  have hR : 0 ≤ R := by unfold R; positivity
  let L := 2 + ⌊R⌋₊
  have hL : R ≤ (L : ℝ) := by
    simp only [L, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.lt_floor_add_one R]
  have hbound : HodgeBasisBound w a B m k L := by
    refine ⟨Nat.le_add_right _ _, fun j hj p => ?_⟩
    apply basisBound_of_lie_span hB m j p T hs hH hT
    have hd : Fintype.card (Word r m j) ≤ D := card_word_mono hj
    have hm : (hodgeMatrixFactor r m j : ℝ) ≤ M := Nat.cast_le.mpr (hodgeMatrixFactor_mono hj)
    have ha : 1 + 2 * (Fintype.card (Word r m j) : ℝ) ≤ 1 + 2 * (D : ℝ) := by gcongr
    have hb : 1 + (1 + hodgeMatrixFactor r m j * H) ≤ (2 + M) * (1 + H) := by
      nlinarith only [mul_le_mul_of_nonneg_right hm hH, hH, hM]
    refine le_trans ?_ hL
    apply le_trans _ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC h1)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hd))
    apply pow_le_pow_left₀ (by positivity)
    rw [show C * (1 + H) = (1 + 2 * D) * ((2 + M) * (1 + H)) by unfold C; ring]
    exact mul_le_mul ha hb (by positivity) (by positivity)
  calc
    _ ≤ (L : ℝ) := Nat.cast_le.mpr (basisHeight_le w a B m k hbound)
    _ ≤ 2 + R := by
      simp only [L, Nat.cast_add, Nat.cast_ofNat]
      exact add_le_add le_rfl (Nat.floor_le hR)
    _ ≤ _ := by
      rw [add_mul, show R = C ^ N * (1 + H) ^ N from mul_pow ..]
      exact add_le_add (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2) (one_le_pow₀ h1)) le_rfl

end ZilberPink.Coordinates.Tensor
