import ZilberPink.LinearDetector
import ZilberPink.IntegerKernel

/-!
# Integral Lie bases of bounded size

For fixed bounds on the detector format, the coordinates of
an integral complex basis of the Lie space grow at most
polynomially with the largest coordinate of the detector.
-/

namespace ZilberPink.Coordinates.Tensor

open Module

variable {r : ℕ} {G : Set (Mat r)}

private theorem lift_basis {I : Type} (hG : RationalGroup G) (A : Matrix I (Fin r × Fin r) ℤ)
    (hA : ∀ X : Mat r, X ∈ lieSpace hG ↔ (A.map (Int.castRingHom ℂ)).mulVec (Stack.flatten X) = 0)
    {l : ℕ} (b : Basis (Fin l) ℂ (IntegerKernel.kernel A)) (v : Fin l → Fin r × Fin r → ℤ)
    (he : ∀ i j, (b i).val j = (v i j : ℂ)) {H : ℝ} (hv : ∀ i j, |(v i j : ℝ)| ≤ H) :
    ∃ t ≤ r * r, ∃ T : Fin t → Matrix (Fin r) (Fin r) ℤ,
      LinearIndependent ℂ (fun i => (T i).map (Int.castRingHom ℂ)) ∧
      Submodule.span ℂ (Set.range (fun i => (T i).map (Int.castRingHom ℂ))) = lieSpace hG ∧
      ∀ i j k, ‖(T i j k : ℂ)‖ ≤ H := by
  let K := IntegerKernel.kernel A
  let L := (Stack.flatten (I := Fin r)).symm.toLinearMap.comp K.subtype
  have hi : Function.Injective L := Stack.flatten.symm.injective.comp Subtype.val_injective
  have hr : L.range = lieSpace hG := by
    ext X
    rw [hA]
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro h
      exact ⟨⟨Stack.flatten X, h⟩, rfl⟩
  let T : Fin l → Matrix (Fin r) (Fin r) ℤ := fun i j k => v i (j, k)
  have hT : (fun i => (T i).map (Int.castRingHom ℂ)) = L ∘ b :=
    funext fun i => Matrix.ext fun j k => (he i (j, k)).symm
  have hl : LinearIndependent ℂ (L ∘ b) := b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hi)
  have hn : l ≤ r * r := by simpa [Mat, finrank_matrix] using hl.fintype_card_le_finrank
  refine ⟨l, hn, T, hT.symm ▸ hl, ?_, fun i j k => ?_⟩
  · rw [hT, Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map, hr]
  · rw [Complex.norm_intCast]
    exact hv i (j, k)

/-- One uniform bound for the linearized equations, before multiplying
by the square of the height of the detecting vector. -/
noncomputable def lieMatrixFactor (r m k : ℕ) : ℝ := 2 * Fintype.card (Word r m k) * (↑(k * m) : ℝ)

theorem lieMatrixFactor_nonneg (r m k : ℕ) : 0 ≤ lieMatrixFactor r m k := by
  unfold lieMatrixFactor
  positivity

theorem lieMatrixFactor_mono {m k m' k' : ℕ} (hm : m ≤ m') (hk : k ≤ k') :
    lieMatrixFactor r m k ≤ lieMatrixFactor r m' k' := by
  have hp : (r + 1) ^ m ≤ (r + 1) ^ m' := Nat.pow_le_pow_right (by omega) hm
  have hc : Fintype.card (Word r m k) ≤ Fintype.card (Word r m' k') := by
    simp only [card_word]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul hp hp) _).trans (Nat.pow_le_pow_right (by positivity) hk)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity))
    (Nat.cast_le.mpr (Nat.mul_le_mul hk hm)) (by positivity) (by positivity)

noncomputable def lieBasisBound (r m k : ℕ) (H : ℝ) : ℝ :=
  ((1 + 2 * (r * r : ℕ)) * (1 + lieMatrixFactor r m k * H ^ 2)) ^ (3 ^ (r * r) : ℕ)

theorem LineDetector.bounded_integral_lie_basis (D : LineDetector G) (hG : RationalGroup G)
    {m k : ℕ} (hm : D.m ≤ m) (hk : D.k ≤ k) {H : ℝ} (hn : 0 ≤ H) (hb : ∀ s, ‖D.v s‖ ≤ H) :
    ∃ l ≤ r * r, ∃ T : Fin l → Matrix (Fin r) (Fin r) ℤ,
      LinearIndependent ℂ (fun i => (T i).map (Int.castRingHom ℂ)) ∧
      Submodule.span ℂ (Set.range (fun i => (T i).map (Int.castRingHom ℂ))) = lieSpace hG ∧
      ∀ i j t, ‖(T i j t : ℂ)‖ ≤ lieBasisBound r m k H := by
  obtain ⟨A, ha, he⟩ := D.exists_integral_lie_matrix hG hn hb
  let M := lieMatrixFactor r m k
  have hh : ∀ i j, |(A i j : ℝ)| ≤ M * H ^ 2 := by
    intro i j
    rw [← Complex.norm_intCast]
    exact (ha i j).trans (mul_le_mul_of_nonneg_right (lieMatrixFactor_mono hm hk) (sq_nonneg H))
  obtain ⟨b, v, hv, hB⟩ := IntegerKernel.bounded_basis A (M * H ^ 2)
    (mul_nonneg (lieMatrixFactor_nonneg ..) (sq_nonneg H)) hh
  refine lift_basis hG A he b v hv ?_
  simpa only [Fintype.card_prod, Fintype.card_fin, lieBasisBound] using hB

theorem uniform_integral_lie_basis (r m k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ {G : Set (Mat r)} (hG : RationalGroup G) (D : LineDetector G),
      D.m ≤ m → D.k ≤ k → ∀ H : ℝ, 0 ≤ H → (∀ s, ‖D.v s‖ ≤ H) →
      ∃ l ≤ r * r, ∃ T : Fin l → Matrix (Fin r) (Fin r) ℤ,
        LinearIndependent ℂ (fun i => (T i).map (Int.castRingHom ℂ)) ∧
        Submodule.span ℂ (Set.range (fun i => (T i).map (Int.castRingHom ℂ))) = lieSpace hG ∧
        ∀ i j t, ‖(T i j t : ℂ)‖ ≤ C * (1 + H) ^ N := by
  let M := lieMatrixFactor r m k
  have hM : 0 ≤ M := lieMatrixFactor_nonneg ..
  let C : ℝ := 1 + 2 * (r * r : ℕ)
  have hC : 0 < C := by unfold C; positivity
  let N := 3 ^ (r * r)
  refine ⟨(C * (1 + M)) ^ N, 2 * N, by positivity, ?_⟩
  intro G hG D hm hk H hn hb
  obtain ⟨l, hl, T, hi, hs, he⟩ := D.bounded_integral_lie_basis hG hm hk hn hb
  have hh : 1 + M * H ^ 2 ≤ (1 + M) * (1 + H) ^ 2 := by
    nlinarith only [hn, hM, mul_nonneg hM hn, sq_nonneg H]
  refine ⟨l, hl, T, hi, hs, fun i j t => (he i j t).trans ?_⟩
  change (C * (1 + M * H ^ 2)) ^ N ≤ _
  rw [pow_mul, ← mul_pow, mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hh hC.le) _

end ZilberPink.Coordinates.Tensor
