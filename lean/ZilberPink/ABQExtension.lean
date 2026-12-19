import ZilberPink.ABQMatrix
import Mathlib.FieldTheory.KrullTopology

/-!
# Restricting a supplied dyadic representation to a finite extension

A group above the Galois group is given along with its
dyadic representation. If the image initially contains
a geometric subgroup, the index lost in that subgroup
after restricting the field is at most the field degree.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Matrix (Fin r) (Fin r) R)

private theorem restriction_index (H : Subgroup Γ) (hi : H.index ≠ 0)
    {D : Subgroup (Matrix (Fin r) (Fin r) R)ˣ} (hD : D ≤ τ.toHomUnits.range) :
    let N := (τ.comp H.subtype).toHomUnits.range.relIndex D
    N ≠ 0 ∧ N ≤ H.index := by
  let f := τ.toHomUnits
  let C := (τ.comp H.subtype).toHomUnits.range
  have hm : H ≤ C.comap f := fun g hg => ⟨⟨g,hg⟩,rfl⟩
  have hd := Subgroup.index_dvd_of_le hm
  rw [Subgroup.index_comap] at hd
  have hc : C.relIndex f.range ≠ 0 := fun he => hi (eq_zero_of_zero_dvd (he ▸ hd))
  exact ⟨fun he => hc (Subgroup.relIndex_eq_zero_of_le_right hD he),
    (Subgroup.relIndex_le_of_le_right hD hc).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F] (ρ : Γ →* (F ≃ₐ[K] F)) (L : IntermediateField K F)

def overField : L.fixingSubgroup.comap ρ →* Matrix (Fin r) (Fin r) R :=
  τ.comp (L.fixingSubgroup.comap ρ).subtype

theorem overField_index [IsGalois K F] [FiniteDimensional K L]
    {D : Subgroup (Matrix (Fin r) (Fin r) R)ˣ} (hD : D ≤ τ.toHomUnits.range) :
    let N := (overField τ ρ L).toHomUnits.range.relIndex D
    N ≠ 0 ∧ N ≤ finrank K L := by
  let H := L.fixingSubgroup.comap ρ
  have he := L.finrank_eq_fixingSubgroup_index
  have hi : L.fixingSubgroup.index ≠ 0 := he ▸ (Module.finrank_pos : 0 < finrank K L).ne'
  have hn : H.index ≠ 0 := by
    rw [show H.index = L.fixingSubgroup.relIndex ρ.range from Subgroup.index_comap _ _]
    exact fun h => hi (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  have hb : H.index ≤ finrank K L := by
    rw [he,show H.index = L.fixingSubgroup.relIndex ρ.range from Subgroup.index_comap _ _,
      ← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by simpa using hi)
  obtain ⟨hne,hle⟩ := restriction_index τ H hn hD
  exact ⟨hne,hle.trans hb⟩

theorem overField_contains_kernel {D : Subgroup (Matrix (Fin r) (Fin r) R)ˣ} (hD : D ≤ ρ.ker.map τ.toHomUnits) :
    D ≤ (overField τ ρ L).toHomUnits.range := by
  intro u hu
  obtain ⟨g,hg,rfl⟩ := hD hu
  have hz : g ∈ L.fixingSubgroup.comap ρ := by
    change ρ g ∈ L.fixingSubgroup
    rw [show ρ g = 1 from hg]
    exact L.fixingSubgroup.one_mem
  exact ⟨⟨g,hz⟩,rfl⟩

end MatrixRows

end
end ZilberPink.DyadicOrbit
