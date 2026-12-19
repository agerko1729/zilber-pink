import ZilberPink.ZCFiniteEnergy
import ZilberPink.YFUniform
import ZilberPink.YWSize

/-!
# Whole energies and reduction of integral characters

A character can use any realizing complex matrix system with
quasi-unipotent ends. This class needs no semisimplicity.
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian MulAction

variable {F G Ω : Type*} [Group F] [TopologicalSpace Ω] [PreconnectedSpace Ω]

def wholeCharacters (X : FlatCover F Ω) (P : Finset ℂ) (t : ℝ) (r : ℕ) (E : ℝ) : Set (F → ℤ) :=
  {χ | ∃ ρ : F →* Mat r, (∀ a, (ρ a).trace = (χ a : ℂ)) ∧ QuasiUnipotentEnds X ρ P t ∧
    sInf (wholeValues X ρ) ≤ E}

variable {X : FlatCover F Ω} {P : Finset ℂ} {p : Ω} {t : ℝ} (H : PuncturedLine X P p t) {r : ℕ}

include H

omit [PreconnectedSpace Ω] in
theorem PuncturedLine.scalar_of_whole (E : ℝ) :
    wholeCharacters X P t r E ⊆ scalarCharacters X P t r (16 * E) := by
  rintro χ ⟨ρ, hχ, hp, he⟩
  refine ⟨ρ, hχ, (H.scalar_le ρ).trans ?_⟩
  linarith only [H.compact_le_whole (H.whole_nonempty hp), he]

theorem PuncturedLine.finite_whole_characters (E : ℝ) : (wholeCharacters X P t r E).Finite :=
  (H.finite_scalar_characters (16 * E)).subset (H.scalar_of_whole E)

theorem PuncturedLine.whole_unique {E : ℝ} {a b : F → ℤ} {m : ℕ}
    (ha : a ∈ wholeCharacters X P t r E) (hb : b ∈ wholeCharacters X P t r E)
    (hc : ∀ z, Int.ModEq (2 ^ m) (a z) (b z))
    (hm : shortBound r P.card t (16 * E) < ((m : ℝ) - 1) * Real.log 2) : a = b :=
  H.low_energy_unique (H.scalar_of_whole E ha) (H.scalar_of_whole E hb) hc hm

theorem PuncturedLine.whole_finite_orbit_iff [Group G] [MulDistribMulAction G F]
    (χ : TraceFunction F ℤ)
    (hr : ∀ g : G, ∃ ρ : F →* Mat r, (∀ a, (ρ a).trace = ((g • χ).val a : ℂ)) ∧
      QuasiUnipotentEnds X ρ P t) :
    (orbit G χ).Finite ↔ ∃ E : ℝ, ∀ g : G, (g • χ).val ∈ wholeCharacters X P t r E := by
  constructor
  · intro hf
    have h (y : orbit G χ) : ∃ d, y.val.val ∈ wholeCharacters X P t r d := by
      obtain ⟨g, he⟩ := y.property
      obtain ⟨ρ, hρ, hp⟩ := hr g
      rw [← he]
      exact ⟨_, ρ, hρ, hp, le_rfl⟩
    choose d hd using h
    letI : Finite (orbit G χ) := hf.to_subtype
    obtain ⟨B, hB⟩ := (finite_range d).bddAbove
    refine ⟨B, fun g => ?_⟩
    obtain ⟨ρ, hρ, hp, he⟩ := hd ⟨_, g, rfl⟩
    exact ⟨ρ, hρ, hp, he.trans (hB (mem_range_self _))⟩
  rintro ⟨E, he⟩
  refine Set.Finite.of_injOn (f := TraceFunction.val) ?_ ?_ (H.finite_whole_characters (r := r) E)
  · rintro _ ⟨g, rfl⟩
    exact he g
  intro x _ y _ h
  ext a
  exact congrFun h a

end ZilberPink.Energy.Cut
