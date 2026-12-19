import ZilberPink.YGCovering
import ZilberPink.CharacterProjected
import ZilberPink.ParameterClosedFiber

/-!
# Labeling the points of a finite planar cover on a small disk
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}

/-- The number of sheets is independent of the planar parameter. -/
structure Sheets (π : Ω → punctured P) where
  cover : IsCoveringMap π
  degree : ℕ
  size : ∀ t, (π ⁻¹' {t}).Finite ∧ (π ⁻¹' {t}).ncard = degree

theorem exists_sheets (hc : IsCoveringMap π) (t : punctured P) (h : (π ⁻¹' {t}).Finite) :
    Nonempty (Sheets π) := by
  letI := pathConnected_punctured P
  refine ⟨⟨hc,(π ⁻¹' {t}).ncard,fun z => ?_⟩⟩
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z t)
  let e : (π ⁻¹' {z}) ≃ (π ⁻¹' {t}) :=
    Equiv.ofBijective (hc.monodromy γ) (hc.monodromy_bijective γ)
  letI := h.to_subtype
  letI := Finite.of_injective e e.injective
  exact ⟨Set.toFinite _,by simpa using Nat.card_congr e⟩

namespace Sheets
variable (S : Sheets π)

abbrev A := PlaneAtlas.ofCovering (isOpen_punctured P) S.cover
abbrev I := Fin S.degree

def fiber (t : punctured P) := (S.size t).1.toFinset

theorem mem_fiber (t : punctured P) (x : Ω) : x ∈ S.fiber t ↔ π x = t :=
  (S.size t).1.mem_toFinset

theorem card_fiber (t : punctured P) : (S.fiber t).card = S.degree := by
  rw [← (S.size t).2,Set.ncard_eq_toFinset_card _ (S.size t).1]
  rfl

def enumerate (t : punctured P) : S.I ≃ S.fiber t :=
  Fintype.equivOfCardEq (by simp [I,S.card_fiber])

def list (t : punctured P) (i : S.I) : Ω := (S.enumerate t i).val

theorem list_inj (t : punctured P) : Injective (S.list t) :=
  Subtype.val_injective.comp (S.enumerate t).injective

theorem list_proj (t : punctured P) (i) : π (S.list t i) = t :=
  (S.mem_fiber t _).mp (S.enumerate t i).property

theorem list_surj {t : punctured P} {x : Ω} (h : π x = t) : ∃ i, S.list t i = x := by
  obtain ⟨i,hi⟩ := (S.enumerate t).surjective ⟨x,(S.mem_fiber t x).mpr h⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end Sheets

end
end ZilberPink.RiemannCover
