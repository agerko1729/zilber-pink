import ZilberPink.BoxHilbertReturns
import ZilberPink.BoxHilbertDyadic
import ZilberPink.BoxHilbertAvoid

/-!
# Coarse returns on a complex ball of prescribed dyadic resolution
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Precision Precision.DiskMoments Coordinates
open Separation (CoeffField)
variable {n q : ℕ} {E F : CoeffField}

theorem mass_mono [NumberField F] (A : Point E q) (hF : A.field ≤ F) {U V : Set (Vec q)}
    (h : U ⊆ V) : A.mass hF U ≤ A.mass hF V := by
  unfold Point.mass LineApprox.mass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ hu => ⟨hu.1,h hu.2⟩) (Set.toFinite _))

variable [NumberField E] (P : PrimeChart.Spec q) (π : Fin n → Fin q)
  {p : Poly E n} {y : Vec n} {R : ℝ} {m : ℕ}

theorem ball_returns (hE : Gaussian.field ≤ E) (hp : p ≠ 0) (hR : 2/(2:ℝ)^m < R)
    (hy : ∀ i, ‖y i‖ + 1 ≤ (2:ℝ)^m) (d : ℕ)
    (hd : ∀ z ∈ Metric.ball y R ∩ avoids p, ∃ s : Finset (Vec q), s.card ≤ d ∧
      ∀ v, FieldCover.Affine.Generic E P v → v ∘ π = z → v ∈ s)
    (T : Set (Vec q)) (ht : ∀ z ∈ Metric.ball y R ∩ avoids p, ∃ v ∈ PrimeChart.locus P ∩ T, v ∘ π = z) :
    ∃ A : Point E q, A.val ∈ PrimeChart.locus P ∩ T ∧ A.val ∘ π ∈ Metric.ball y R ∩ avoids p ∧ A.heights π (5*m+13) ∧
      ∀ (F : CoeffField) [NumberField F] (hF : A.field ≤ F) (W : Set (Vec q)),
        (∀ z ∈ Metric.ball y R ∩ avoids p, ∃ v ∈ PrimeChart.locus P ∩ W, v ∘ π = z) →
        1 ≤ A.mass hF {v ∈ W | v ∘ π ∈ Metric.ball y R ∩ avoids p} * (Module.finrank ℚ E * d : ℕ) := by
  obtain ⟨B,h₁,h₂,hm⟩ := exists_box hE y m hR hy
  have hu := B.pull_region (p:=p) hm
  obtain ⟨A,hA,hπ,h,hh⟩ := B.returns P π (B.pull_nonzero hp) h₁ h₂ d
    (fun z hz => hd _ (hu ⟨z,hz,rfl⟩)) T (fun z hz => ht _ (hu ⟨z,hz,rfl⟩))
  rw [show 3*(m+2)+1+2*(m+2)+2 = 5*m+13 by omega] at h
  refine ⟨A,hA,hu hπ,h,fun F _ hF W hW => ?_⟩
  refine (hh F hF W (fun z hz => hW _ (hu ⟨z,hz,rfl⟩))).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact mass_mono A hF (fun _ hv => ⟨hv.1.2,hu hv.2⟩)

end
end ZilberPink.BoxHilbert
