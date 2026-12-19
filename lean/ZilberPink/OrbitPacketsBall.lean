import ZilberPink.OrbitPacketsEquations
import ZilberPink.OrbitPacketsChoice
import ZilberPink.BoxHilbertBall

/-!
# Simultaneous arithmetic returns on complex balls

The designated lift and all other sheets may lie on different
components over the complex field. The height bound controls the
projected coordinates.
-/

namespace ZilberPink.BoxHilbert

open Precision Precision.DiskMoments Coordinates FieldCover
open Separation (CoeffField)
noncomputable section
variable {n q : ℕ} {E : CoeffField}

variable [NumberField E] (P : PrimeChart.Spec q) (π : Fin n → Fin q)
  {p : Poly E n} {y : Vec n} {R : ℝ} {m : ℕ}

theorem ball_returns_zeros (hE : Gaussian.field ≤ E) (hp : p ≠ 0) (hR : 2/(2:ℝ)^m < R)
    (hy : ∀ i, ‖y i‖ + 1 ≤ (2:ℝ)^m) (d : ℕ)
    (hd : ∀ z ∈ Metric.ball y R ∩ avoids p, ∃ s : Finset (Vec q), s.card ≤ d ∧
      ∀ v, FieldCover.Affine.Generic E P v → v ∘ π = z → v ∈ s)
    (T : Set (Vec q)) (ht : ∀ z ∈ Metric.ball y R ∩ avoids p, ∃ v ∈ Affine.Zeros E P ∩ T, v ∘ π = z) :
    ∃ A : Point E q, A.val ∈ Affine.Zeros E P ∩ T ∧ A.val ∘ π ∈ Metric.ball y R ∩ avoids p ∧ A.heights π (5*m+13) ∧
      ∀ (F : CoeffField) [NumberField F] (hF : A.field ≤ F) (W : Set (Vec q)),
        (∀ z ∈ Metric.ball y R ∩ avoids p, ∃ v ∈ Affine.Zeros E P ∩ W, v ∘ π = z) →
        1 ≤ A.mass hF {v ∈ W | v ∘ π ∈ Metric.ball y R ∩ avoids p} * (Module.finrank ℚ E * d : ℕ) := by
  obtain ⟨B,h₁,h₂,hm⟩ := exists_box hE y m hR hy
  have hu := B.pull_region (p:=p) hm
  have hl (z) (hz : z ∈ region (B.pull p)) : ∃ v ∈ Affine.Zeros E P, v ∘ π = B.stretch z := by
    obtain ⟨v,hv,he⟩ := ht _ (hu ⟨z,hz,rfl⟩)
    exact ⟨v,hv.1,he⟩
  obtain ⟨D,hD,h⟩ := B.equations_zeros P π hE (region_open _) (region_nonempty (B.pull_nonzero hp)) hl d
    (fun z hz => hd _ (hu ⟨z,hz,rfl⟩))
  obtain ⟨C⟩ := exists_choice (B.proj P π) D (Affine.coord E P) _ (B.pull_nonzero hp) h
  have hz (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) :
      B.stretch (σ ∘ C.val) ∈ Metric.ball y R ∩ avoids p := hu ⟨_,C.mem σ hσ,rfl⟩
  have hz' : B.stretch C.val ∈ Metric.ball y R ∩ avoids p := hz (RingEquiv.refl _) (fun _ => rfl)
  obtain ⟨v,hv,hπ⟩ := ht _ hz'
  obtain ⟨w,hw,he⟩ := B.above_zeros P π C (RingEquiv.refl _) (fun _ => rfl) hv.1 hπ
  obtain ⟨A,hA,-,ha,hh⟩ := C.packet hw
  have he' : A.val = v := ha.trans he
  rw [← he'] at hv hπ
  have hb := B.heights P π C h₁ h₂ A hA hπ
  rw [show 3*(m+2)+1+2*(m+2)+2 = 5*m+13 by omega] at hb
  refine ⟨A,hv,hπ.symm ▸ hz',hb,fun F _ hF W hW => ?_⟩
  let V := {v ∈ W | v ∘ π ∈ Metric.ball y R ∩ avoids p}
  have h' : 1 ≤ A.mass hF V * (Module.finrank ℚ E * D : ℕ) := by
    refine hh F hF V fun σ hσ => ?_
    obtain ⟨t,ht',htπ⟩ := hW _ (hz σ hσ)
    obtain ⟨u,hu',he''⟩ := B.above_zeros P π C σ hσ ht'.1 htπ
    exact ⟨u,hu',he''.symm ▸ (show t ∈ V from ⟨ht'.2,htπ.symm ▸ hz σ hσ⟩)⟩
  refine h'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hD)) ?_)
  unfold Point.mass LineApprox.mass
  positivity

end
end ZilberPink.BoxHilbert
