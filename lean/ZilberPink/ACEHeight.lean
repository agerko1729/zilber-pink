import ZilberPink.ACEKernel

/-!
# Polynomial bound in a fixed tensor format
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r m k H : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

def actionBound (q H : ℕ) : ℕ := 2 + ((1+2*q)*(2+(1+q)*H))^(3^q:ℕ)

theorem HasShortAction.basisBound (h : HasShortAction (pointGroup w a B) m k H)
    (hB : Polarized w a Q B) (p : ℤ) :
    BasisBound (hodgeVectors w a B m k p) (actionBound (Fintype.card (Word r m k)) H) := by
  obtain ⟨J,A,hA,he⟩ := h.hodge_kernel hB p
  let q := Fintype.card (Word r m k)
  have hL : ((1 + 2*(q:ℝ)) * (1+(1+(1+q:ℕ)*(H:ℝ))))^(3^q:ℕ) ≤ (actionBound q H:ℝ) := by
    unfold actionBound
    push_cast
    rw [← add_assoc 1 1,one_add_one_eq_two]
    exact le_add_of_nonneg_left (by norm_num)
  obtain ⟨b, v, hv, hh⟩ := IntegerKernel.bounded_basis A (1 + (1 + Fintype.card (Word r m k):ℕ) * (H:ℝ))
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

private theorem card_word_mono {j : ℕ} (h : j ≤ k) :
    Fintype.card (Word r m j) ≤ Fintype.card (Word r m k) := by
  simp only [card_word]
  exact Nat.pow_le_pow_right (by positivity) h

theorem actionBound_mono {i j : ℕ} (h : i ≤ j) : actionBound i H ≤ actionBound j H := by
  unfold actionBound
  apply Nat.add_le_add_left
  have he : (1+2*i)*(2+(1+i)*H) ≤ (1+2*j)*(2+(1+j)*H) := by gcongr
  exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by positivity)
    (Nat.pow_le_pow_right (by decide : 0 < 3) h))

theorem basisHeight_of_short_action (hB : Polarized w a Q B)
    (h : ∀ j ≤ k, HasShortAction (pointGroup w a B) m j H) :
    basisHeight w a B m k ≤ actionBound (Fintype.card (Word r m k)) H := by
  apply basisHeight_le
  exact ⟨Nat.le_add_right _ _,fun j hj p =>
    ((h j hj).basisBound hB p).mono (actionBound_mono (card_word_mono hj))⟩

end ZilberPink.Coordinates.Tensor
