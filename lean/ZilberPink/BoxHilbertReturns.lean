import ZilberPink.BoxHilbertGeneric
import ZilberPink.BoxHilbertMarked

/-!
# Unconditional simultaneous coarse returns over an arithmetic polydisk

Only the height of the box, the degree of the constants, and the
generic fiber bound enter the estimates. There is no bound on the
coefficients of the exceptional test or on the number of designated
sheets. The height estimate concerns projected coordinates.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Precision Precision.DiskMoments
open Coordinates Precision.DiskMoments.FieldCover
open Separation (CoeffField)
variable {n q : ℕ} {E : CoeffField}

namespace Box
variable (B : Box E n) (P : PrimeChart.Spec q) (π : Fin n → Fin q)

variable [NumberField E] {p : Poly E n} {k l : ℕ}

theorem returns (hp : p ≠ 0) (h₁ : ∀ i, HeightLE (B.center i) k) (h₂ : HeightLE B.scalar l)
    (d : ℕ)
    (hd : ∀ z ∈ region p, ∃ s : Finset (Vec q), s.card ≤ d ∧
      ∀ v, Affine.Generic E P v → v ∘ π = B.stretch z → v ∈ s)
    (T : Set (Vec q)) (ht : ∀ z ∈ region p, ∃ v ∈ PrimeChart.locus P ∩ T, v ∘ π = B.stretch z) :
    ∃ A : Point E q, A.val ∈ PrimeChart.locus P ∩ T ∧ A.val ∘ π ∈ B.stretch '' region p ∧ A.heights π (k+l+2) ∧
      ∀ (F : CoeffField) [NumberField F] (hF : A.field ≤ F) (W : Set (Vec q)),
        (∀ z ∈ region p, ∃ v ∈ PrimeChart.locus P ∩ W, v ∘ π = B.stretch z) →
        1 ≤ A.mass hF {v ∈ PrimeChart.locus P ∩ W | v ∘ π ∈ B.stretch '' region p} * (Module.finrank ℚ E * d : ℕ) := by
  have hl (z) (hz : z ∈ region p) : ∃ v ∈ PrimeChart.locus P, v ∘ π = B.stretch z := by
    obtain ⟨v,hv,he⟩ := ht z hz
    exact ⟨v,hv.1,he⟩
  obtain ⟨D,hD,h⟩ := B.equations P π (region_open p) (region_nonempty hp) hl d hd
  obtain ⟨C⟩ := exists_choice (B.proj P π) D (Affine.coord E P) p hp h
  have hz : C.val ∈ region p := C.mem (RingEquiv.refl _) (fun _ => rfl)
  obtain ⟨v,hv,hπ⟩ := ht _ hz
  obtain ⟨A,hA,rfl⟩ := B.marked P π C hv.1 hπ
  refine ⟨A,hv,⟨_,hz,hπ.symm⟩,B.heights P π C h₁ h₂ A hA hπ,fun F _ hF W hw => ?_⟩
  let V := {v ∈ PrimeChart.locus P ∩ W | v ∘ π ∈ B.stretch '' region p}
  have he : ∀ z ∈ region p, ∃ v ∈ PrimeChart.locus P ∩ V, v ∘ π = B.stretch z := by
    intro z hz
    obtain ⟨v,hv,hπ⟩ := hw z hz
    exact ⟨v,⟨hv.1,hv,z,hz,hπ.symm⟩,hπ⟩
  have hm := B.mass P π C A hA hv.1 hπ V he F hF
  refine hm.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hD)) ?_)
  unfold Point.mass LineApprox.mass
  positivity

end Box
end
end ZilberPink.BoxHilbert
