import ZilberPink.YXConclusion
import ZilberPink.YFBounded

/-!
# Bounded compact energy gives only finitely many integral characters
-/

namespace ZilberPink.Energy.Cut

open Set Filter Hermitian

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {P : Finset ℂ} {p : Ω} {t : ℝ}

theorem exists_scale (he : X.base = (P : Set ℂ)ᶜ) (hd : RightDeck X)
    (hn : P.Nonempty) (p : Ω) : ∃ t, PuncturedLine X P p t := by
  let Q := insert (X.z p) P
  have hb : ∀ᶠ t : ℝ in atTop, ∀ z ∈ Q, ‖z‖ ≤ Real.exp t :=
    (eventually_all_finset Q).mpr fun z _ => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop ‖z‖)
  have hg : ∀ᶠ t : ℝ in atTop, ∀ z ∈ Q, ∀ w ∈ Q, z ≠ w → Real.exp (-t) ≤ dist z w := by
    refine (eventually_all_finset Q).mpr fun z _ => (eventually_all_finset Q).mpr fun w _ => ?_
    filter_upwards [eventually_ge_atTop (-Real.log (dist z w))] with t ht h
    rw [← Real.exp_log (dist_pos.mpr h), Real.exp_le_exp]
    linarith only [ht]
  obtain ⟨t, ht, hs, hh⟩ := ((eventually_ge_atTop 0).and (hb.and hg)).exists
  exact ⟨t, he, hd, ht, hn, hs, hh⟩

def energyCharacters (X : FlatCover F Ω) (P : Finset ℂ) (t : ℝ) (r : ℕ) (E : ℝ) : Set (F → ℤ) :=
  {χ | ∃ ρ : F →* Mat r, (∀ a, (ρ a).trace = (χ a : ℂ)) ∧ compactEnergy X ρ P t ≤ E}

theorem PuncturedLine.finite_characters [PreconnectedSpace Ω] (H : PuncturedLine X P p t)
    (r : ℕ) (E : ℝ) : (energyCharacters X P t r E).Finite := by
  obtain ⟨S, hS, h⟩ := H.short_traces
  let C := Real.log (1 + r) + 2 * (r : ℝ) ^ 2 * coefficient P.card t * Real.sqrt E
  refine (boundedCharacters_finite hS.alphabet_finite hS.alphabet_generates r C).subset ?_
  rintro χ ⟨ρ, hχ, he⟩
  refine ⟨⟨ρ, hχ⟩, ?_⟩
  rintro _ ⟨w, hw, hl, rfl⟩
  have ht := h r ρ w hw
  rw [hχ, Complex.norm_intCast] at ht
  refine ht.trans ?_
  have hlen : (w.length : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by exact_mod_cast hl
  have hc := coefficient_nonneg P.card H.scale
  unfold C
  gcongr

end ZilberPink.Energy.Cut
