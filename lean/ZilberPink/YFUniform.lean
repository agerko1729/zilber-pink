import ZilberPink.YFFinite
import ZilberPink.Energy.Transport

/-!
# Character orbits and uniform energy bounds

One representation per character suffices. The
bound need only apply to the compact core of the
marked fiber.
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian MulAction

variable {F G Ω : Type*} [Group F] [TopologicalSpace Ω] [PreconnectedSpace Ω]
    {X : FlatCover F Ω} {P : Finset ℂ} {p : Ω} {t : ℝ}
    (H : PuncturedLine X P p t) {r : ℕ}

include H

theorem PuncturedLine.uniform_iff_finite (A : Set (TraceFunction F ℤ))
    (ha : ∀ χ ∈ A, ∃ ρ : F →* Mat r, ∀ a, (ρ a).trace = (χ.val a : ℂ)) :
    (∃ E : ℝ, ∀ χ ∈ A, χ.val ∈ energyCharacters X P t r E) ↔ A.Finite := by
  constructor
  · rintro ⟨E, he⟩
    refine Set.Finite.of_injOn (f := TraceFunction.val) he ?_ (H.finite_characters r E)
    intro x _ y _ h
    ext a
    exact congrFun h a
  intro h
  choose ρ hρ using fun χ : A => ha χ.val χ.property
  letI : Finite A := h.to_subtype
  let e := fun χ : A => compactEnergy X (ρ χ) P t
  obtain ⟨B, hB⟩ := (finite_range e).bddAbove
  exact ⟨B, fun χ hχ => ⟨ρ ⟨χ, hχ⟩, hρ ⟨χ, hχ⟩, hB (show e ⟨χ, hχ⟩ ∈ range e from ⟨_, rfl⟩)⟩⟩

theorem PuncturedLine.finite_orbit_iff [Group G] [MulDistribMulAction G F]
    (χ : TraceFunction F ℤ) (ρ : F →* Mat r) (hρ : ∀ a, (ρ a).trace = (χ.val a : ℂ)) :
    (orbit G χ).Finite ↔ ∃ E : ℝ, ∀ g : G, (g • χ).val ∈ energyCharacters X P t r E := by
  have hh (ψ : TraceFunction F ℤ) (hψ : ψ ∈ orbit G χ) :
      ∃ τ : F →* Mat r, ∀ a, (τ a).trace = (ψ.val a : ℂ) := by
    obtain ⟨g, rfl⟩ := hψ
    exact ⟨ρ.comp (MulDistribMulAction.toMonoidHom F g⁻¹), fun a => hρ _⟩
  rw [← H.uniform_iff_finite _ hh]
  exact ⟨fun ⟨E, h⟩ => ⟨E, fun g => h _ ⟨g, rfl⟩⟩,
    fun ⟨E, h⟩ => ⟨E, fun _ ⟨g, he⟩ => he ▸ h g⟩⟩

end ZilberPink.Energy.Cut
