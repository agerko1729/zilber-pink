import ZilberPink.YFLarge
import ZilberPink.YXConclusion

/-!
# A quantitative positive lower bound for the compact energy
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian Arithmetic

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] [PreconnectedSpace Ω]
    {X : FlatCover F Ω} {P : Finset ℂ} {p : Ω} {t : ℝ}
    (H : PuncturedLine X P p t) {r : ℕ} (ρ : F →* Mat r) (χ : F → ℤ)
    (hi : (range ρ).Infinite) (ht : TraceSeparates ρ) (hc : ∀ a, (ρ a).trace = (χ a : ℂ))

noncomputable def logGap (r : ℕ) : ℝ := Real.log (2 + r) - Real.log (1 + r)

theorem logGap_pos (r : ℕ) : 0 < logGap r :=
  sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

include H hi ht hc

omit [PreconnectedSpace Ω] in
theorem PuncturedLine.gap_of_traces (e : ℝ) {S : Set F}
    (hs : Generators X P p (sizeScale P.card t) (gapScale P.card t) S)
    (h : ∀ w : List F, (∀ a ∈ w, a ∈ alphabet S) → Real.log (1 + ‖(ρ w.prod).trace‖) ≤
        Real.log (1 + r) + w.length * coefficient P.card t * Real.sqrt e) : logGap r ≤
    witnessLength r * coefficient P.card t * Real.sqrt e := by
  obtain ⟨a, ⟨w, hw, hl, rfl⟩, ha⟩ := large_short_trace ρ χ hs.alphabet_finite hs.alphabet_generates hi ht hc
  have hl' : (w.length : ℝ) ≤ witnessLength r := by exact_mod_cast hl
  have hm : (r : ℤ) + 1 ≤ |χ w.prod| := by omega
  have hmr : (r : ℝ) + 1 ≤ |(χ w.prod : ℝ)| := by exact_mod_cast hm
  have hr : Real.log (2 + r) ≤ Real.log (1 + ‖(ρ w.prod).trace‖) := by
    rw [hc, Complex.norm_intCast]
    exact Real.log_le_log (by positivity) (by linarith)
  apply sub_le_iff_le_add'.mpr
  refine (hr.trans (h w hw)).trans ?_
  have hk := coefficient_nonneg P.card H.scale
  gcongr

theorem PuncturedLine.energy_gap : logGap r ≤
    witnessLength r * coefficient P.card t * Real.sqrt (compactEnergy X ρ P t) := by
  obtain ⟨S, hs, h⟩ := H.short_traces
  exact H.gap_of_traces ρ χ hi ht hc _ hs (h r ρ)

theorem PuncturedLine.energy_pos : 0 < compactEnergy X ρ P t := by
  by_contra! he
  have h := H.energy_gap ρ χ hi ht hc
  rw [Real.sqrt_eq_zero_of_nonpos he, mul_zero] at h
  exact (logGap_pos r).not_ge h

theorem PuncturedLine.inverse_bound :
    (compactEnergy X ρ P t)⁻¹ ≤ (witnessLength r * coefficient P.card t / logGap r) ^ 2 := by
  have he := H.energy_pos ρ χ hi ht hc
  have hl := logGap_pos r
  have h := pow_le_pow_left₀ hl.le (H.energy_gap ρ χ hi ht hc) 2
  rw [mul_pow, Real.sq_sqrt he.le] at h
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hl), inv_mul_le_iff₀ he, mul_comm]
  exact h

end ZilberPink.Energy.Cut
