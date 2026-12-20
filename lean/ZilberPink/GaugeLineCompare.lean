import ZilberPink.GaugeLineFamily
import ZilberPink.GaugeLineIso

/-!
# All comparisons are witnessed in countably many finite coefficient spaces
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

theorem Arrow.congr (h : Arrow P a A B F) (hg : Regular P G) (he : ∀ z ∉ P, F z = G z) :
    Arrow P a A B G := by
  refine ⟨hg,fun z hz => ?_,fun z hz => he z hz ▸ h.filtered z hz,fun z hz => he z hz ▸ h.preserves z hz⟩
  have ht : G =ᶠ[𝓝 z] F := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with t ht
    exact (he t ht).symm
  rw [← he z hz]
  exact (h.horizontal z hz).congr_of_eventuallyEq ht

abbrev Format := (Bool → ℕ) × ℕ

def Witness (P : Finset ℂ) (a : Fin r → ℤ) (A B : Data r) (D : Format) (x : Idx Bool r D.2 → ℂ) :=
  let H := family P D.1 x
  Arrow P a A B (H true) ∧ Arrow P a B A (H false) ∧
    ∀ z ∉ P, H false z * H true z = 1 ∧ H true z * H false z = 1

theorem iso_iff_witness : Iso P a A B ↔ ∃ D x, Witness P a A B D x := by
  constructor
  · rintro ⟨F,G,h,k,l⟩
    let Q : Bool → ℂ → Mat r := fun b => cond b F G
    have hq : ∀ i, Regular P (Q i) := by rintro (_|_);exact k.regular;exact h.regular
    obtain ⟨e,n,x,he⟩ := exists_family P Q hq
    have hf : ∀ z ∉ P, F z = family P e x true z := he true
    have hg : ∀ z ∉ P, G z = family P e x false z := he false
    refine ⟨(e,n),x,h.congr (family_regular ..) hf,k.congr (family_regular ..) hg,fun z hz => ?_⟩
    simpa only [← hf z hz,← hg z hz] using l z hz
  rintro ⟨D,x,h,k,l⟩
  exact ⟨_,_,h,k,l⟩

end FilteredLine
end
end ZilberPink.Fuchsian
