import ZilberPink.YFZero
import ZilberPink.YWSize

/-!
# A quantitative positive lower bound for the scalar relaxation
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian Arithmetic

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] [PreconnectedSpace Ω]
    {X : FlatCover F Ω} {P : Finset ℂ} {p : Ω} {t : ℝ}
    (H : PuncturedLine X P p t) {r : ℕ} (ρ : F →* Mat r) (χ : F → ℤ)
    (hi : (range ρ).Infinite) (ht : TraceSeparates ρ) (hc : ∀ a, (ρ a).trace = (χ a : ℂ))

include H hi ht hc

theorem PuncturedLine.scalar_gap : logGap r ≤
    witnessLength r * coefficient P.card t * Real.sqrt (scalarEnergy X ρ P t) := by
  obtain ⟨S, hs, _⟩ := H.short_traces
  exact H.gap_of_traces ρ χ hi ht hc _ hs (H.scalar_traces ρ hs)

theorem PuncturedLine.scalar_pos : 0 < scalarEnergy X ρ P t := by
  by_contra! he
  have h := H.scalar_gap ρ χ hi ht hc
  rw [Real.sqrt_eq_zero_of_nonpos he, mul_zero] at h
  exact (logGap_pos r).not_ge h

theorem PuncturedLine.scalar_inverse_bound :
    (scalarEnergy X ρ P t)⁻¹ ≤ (witnessLength r * coefficient P.card t / logGap r) ^ 2 := by
  have he := H.scalar_pos ρ χ hi ht hc
  have hl := logGap_pos r
  have h := pow_le_pow_left₀ hl.le (H.scalar_gap ρ χ hi ht hc) 2
  rw [mul_pow, Real.sq_sqrt he.le] at h
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hl), inv_mul_le_iff₀ he, mul_comm]
  exact h

omit hi ht in
theorem PuncturedLine.scalar_zero_iff_finite [(matrixRep ρ).IsSemisimpleRepresentation] :
    scalarEnergy X ρ P t = 0 ↔ (range ρ).Finite := by
  constructor
  · intro he
    by_contra h
    have hs : TraceSeparates ρ := fun _ hx hz => matrix_trace_separates ρ hx hz
    exact (H.scalar_pos ρ χ h hs hc).ne' he
  intro hf
  exact le_antisymm ((H.scalar_le ρ).trans_eq (H.zero_of_finite ρ hf).1) (H.scalar_nonneg ρ)

end ZilberPink.Energy.Cut
