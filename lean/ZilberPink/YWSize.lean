import ZilberPink.YWInfimum
import ZilberPink.YFBounded

/-!
# Reduction modulo a power of two separates low-energy integral characters
-/

namespace ZilberPink.Energy.Cut

open Set Filter Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {P : Finset ℂ} {p : Ω} {t : ℝ}

noncomputable def shortBound (r q : ℕ) (t E : ℝ) : ℝ :=
  Real.log (1 + r) + 2 * (r : ℝ) ^ 2 * coefficient q t * Real.sqrt E

def scalarCharacters (X : FlatCover F Ω) (P : Finset ℂ) (t : ℝ) (r : ℕ) (E : ℝ) : Set (F → ℤ) :=
  {χ | ∃ ρ : F →* Mat r, (∀ a, (ρ a).trace = (χ a : ℂ)) ∧ scalarEnergy X ρ P t ≤ E}

variable (H : PuncturedLine X P p t) {r : ℕ}

include H

theorem PuncturedLine.bounded_scalar {S : Set F}
    (hs : Generators X P p (sizeScale P.card t) (gapScale P.card t) S) (E : ℝ) :
    scalarCharacters X P t r E ⊆ boundedCharacters (alphabet S) r (shortBound r P.card t E) := by
  rintro χ ⟨ρ, hχ, he⟩
  refine ⟨⟨ρ, hχ⟩, ?_⟩
  rintro _ ⟨w, hw, hl, rfl⟩
  have ht := H.scalar_traces ρ hs w hw
  rw [hχ, Complex.norm_intCast] at ht
  refine ht.trans ?_
  have hlen : (w.length : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by exact_mod_cast hl
  have hc := coefficient_nonneg P.card H.scale
  unfold shortBound
  gcongr

variable [PreconnectedSpace Ω]

theorem PuncturedLine.finite_scalar_characters (E : ℝ) : (scalarCharacters X P t r E).Finite := by
  obtain ⟨S, hs, _⟩ := H.short_traces
  exact (boundedCharacters_finite hs.alphabet_finite hs.alphabet_generates r _).subset (H.bounded_scalar hs E)

theorem PuncturedLine.low_energy_unique {E : ℝ} {a b : F → ℤ} {m : ℕ}
    (ha : a ∈ scalarCharacters X P t r E) (hb : b ∈ scalarCharacters X P t r E)
    (hc : ∀ z, Int.ModEq (2 ^ m) (a z) (b z))
    (hm : shortBound r P.card t E < ((m : ℝ) - 1) * Real.log 2) : a = b := by
  obtain ⟨S, hs, _⟩ := H.short_traces
  obtain ⟨⟨ρ, hρ⟩, hu⟩ := H.bounded_scalar hs E ha
  obtain ⟨⟨τ, hτ⟩, hv⟩ := H.bounded_scalar hs E hb
  exact trace_eq_of_small_congruent ρ τ hs.alphabet_generates a b hρ hτ hc fun w hw hl =>
    ⟨(hu _ ⟨w, hw, hl, rfl⟩).trans_lt hm, (hv _ ⟨w, hw, hl, rfl⟩).trans_lt hm⟩

end ZilberPink.Energy.Cut
