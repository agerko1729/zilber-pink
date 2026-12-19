import ZilberPink.YWSize
import ZilberPink.Energy.Family

/-!
# The marked-fiber estimates for character lifting

The height premise is a bound on the explicit coefficient
of the marked configuration. The energy premise allows
the normalization of the manuscript.
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] [PreconnectedSpace Ω]
    {X : FlatCover F Ω} {P : Finset ℂ} {t : ℝ} {p : Ω}

noncomputable def fiberConstant (r : ℕ) (B : ℝ) := r + 8 * (r : ℝ) ^ 2 * B

theorem shortBound_le {r q : ℕ} {B b E : ℝ} (hb : 1 ≤ b) (hk : 0 ≤ B)
    (hc : coefficient q t ≤ B * b) :
    shortBound r q t (16 * E) ≤ fiberConstant r B * b * (1 + Real.sqrt E) := by
  have hlog : Real.log (1 + r) ≤ (r : ℝ) := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (r : ℝ))
  have h₁ := hlog.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) r) hb)
  have h₂ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 8 * (r : ℝ) ^ 2 * Real.sqrt E)
  have h₃ : 0 ≤ (r : ℝ) * b * Real.sqrt E := by positivity
  have h₄ : 0 ≤ 8 * (r : ℝ) ^ 2 * B * b := by positivity
  unfold shortBound fiberConstant
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith only [h₁, h₂, h₃, h₄]

theorem PuncturedLine.fiber_estimates (H : PuncturedLine X P p t) (r : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (m : ℕ) (b : Parameters) (c : Constants) (V : Set (TraceFunction F ℤ)) (e : TraceFunction F ℤ → ℝ)
    (height : ∀ T A, Admissible c b m T A → 0 ≤ T ∧ coefficient P.card t ≤ B * b.h * (1 + 4 * T))
    (energy : ∀ v ∈ V, v.val ∈ scalarCharacters X P t r (16 * e v)) :
    ∃ S : Set F, S.Finite ∧ Submonoid.closure S = ⊤ ∧ 0 ≤ fiberConstant r B ∧
      ∀ T A, Admissible c b m T A → ∀ v ∈ V, ∀ w : List F, (∀ a ∈ w, a ∈ S) → w.length ≤ 2 * r ^ 2 →
        Real.log (1 + |(v.val w.prod : ℝ)|) ≤ fiberConstant r B * b.h * (1 + 4 * T) * (1 + Real.sqrt (e v)) := by
  obtain ⟨S, hs, _⟩ := H.short_traces
  refine ⟨alphabet S, hs.alphabet_finite, hs.alphabet_generates, by unfold fiberConstant; positivity, ?_⟩
  intro T A h v hv w hw hl
  have hm := (H.bounded_scalar hs _ (energy v hv)).2 _ ⟨w, hw, hl, rfl⟩
  obtain ⟨hp, hh⟩ := height T A h
  have hk : 1 ≤ b.h * (1 + 4 * T) := one_le_mul_of_one_le_of_one_le b.hh (by linarith)
  rw [mul_assoc B] at hh
  rw [mul_assoc (fiberConstant r B)]
  exact hm.trans (shortBound_le hk hB hh)

end ZilberPink.Energy.Cut
