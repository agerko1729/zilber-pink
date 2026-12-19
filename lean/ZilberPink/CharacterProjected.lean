import ZilberPink.CharacterCount
import ZilberPink.CharacterConnected
import ZilberPink.CharacterComposite
import ZilberPink.EnergyPathFinite

/-!
# Fibers above a punctured parameter plane
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Hermitian Cut
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B] {P : Finset ℂ}
    {q : ℕ} (D : Family B q) {A : Type} (b : (D.sheets A).Total)
    (π : B → punctured P) (hc : IsCoveringMap π)

namespace Family

def projected := π ∘ (Sheets.Total.proj : (D.system b).Total → B)

include hc in
theorem cover_projected : IsCoveringMap (D.projected b π) := by
  letI := (isOpen_punctured P).locPathConnectedSpace
  exact covering_comp (hasBasis_of_isOpen (isOpen_punctured P)) hc (D.system b).covering

def fiber := (D.projected b π) ⁻¹' {π b.proj}

theorem reached_eq : reachedFiber (D.projected b π) (D.start b) = D.fiber b π := by
  ext x
  exact ⟨fun h => h.1,fun h => ⟨h,D.joined_start b x⟩⟩

include hc in
theorem all_fibers (h : (D.fiber b π).Finite) (z : punctured P) :
    ((D.projected b π) ⁻¹' {z}).Finite ∧ ((D.projected b π) ⁻¹' {z}).ncard = (D.fiber b π).ncard := by
  let H := D.cover_projected b π hc
  haveI := pathConnected_punctured P
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z (π b.proj))
  let e : ((D.projected b π) ⁻¹' {z}) ≃ D.fiber b π :=
    Equiv.ofBijective (H.monodromy γ) (H.monodromy_bijective γ)
  letI := h.to_subtype
  letI := Finite.of_injective e e.injective
  exact ⟨Set.toFinite _,by simpa using Nat.card_congr e⟩

include hc in
theorem reduced_fibers (m : ℕ) (b₀ : (D.sheets ℤ).Total) (h : (D.fiber (D.reduced m b₀) π).Finite) (z : ℂ) :
    (D.reducedFiber m b₀ (Subtype.val ∘ π) z).Finite ∧
    (D.reducedFiber m b₀ (Subtype.val ∘ π) z).ncard ≤ (D.fiber (D.reduced m b₀) π).ncard := by
  by_cases hz : z ∈ punctured P
  · have he : D.reducedFiber m b₀ (Subtype.val ∘ π) z = D.projected (D.reduced m b₀) π ⁻¹' {⟨z,hz⟩} := by
      ext u
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    rw [he]
    obtain ⟨hf,hh⟩ := D.all_fibers _ π hc h ⟨z,hz⟩
    exact ⟨hf,hh.le⟩
  rw [show D.reducedFiber m b₀ (Subtype.val ∘ π) z = ∅ from eq_empty_iff_forall_notMem.mpr fun u hu =>
    hz (show z ∈ punctured P from (show (π u.proj).val = z from hu) ▸ (π u.proj).property)]
  simp

def atlas := PlaneAtlas.ofCovering (isOpen_punctured P) (D.cover_projected b π hc)

end Family

end
end ZilberPink.Energy.Characters
