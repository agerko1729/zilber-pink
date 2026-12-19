import ZilberPink.BoxHilbertChoice
import ZilberPink.BoxHilbertCount
import ZilberPink.DiskMomentsPoint

/-!
# Lifting onto arbitrary designated sheets over the box
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Precision.DiskMoments
open Coordinates Precision.DiskMoments.FieldCover
open Separation (CoeffField)
variable {n q : ℕ} {E : CoeffField}

namespace Box
variable (B : Box E n) (P : PrimeChart.Spec q) (π : Fin n → Fin q)

variable {p : Poly E n} {D : ℕ}
  (C : Choice (B.proj P π) D (Affine.coord E P) p)

theorem above (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) {v : Vec q}
    (hv : v ∈ PrimeChart.locus P) (he : v ∘ π = B.stretch (σ ∘ C.val)) :
    ∃ u, Above (B.proj P π) C.φ u ∧ σ ∘ u ∘ Affine.coord E P = v := by
  obtain ⟨u,hu⟩ := Affine.exists_ev E P hv
  refine ⟨σ.symm.toRingHom.comp u.toRingHom,RingHom.ext fun g => ?_,funext fun i => ?_⟩
  · apply σ.injective
    change σ (σ.symm (u (B.proj P π g))) = σ (C.φ g:ℂ)
    rw [σ.apply_symm_apply,map_proj,← Function.comp_assoc,hu,he,shrink_stretch,C.eval σ hσ]
  exact (σ.apply_symm_apply _).trans (congrFun hu i)

theorem above_id {v : Vec q} (hv : v ∈ PrimeChart.locus P) (he : v ∘ π = B.stretch C.val) :
    ∃ u, Above (B.proj P π) C.φ u ∧ u ∘ Affine.coord E P = v :=
  B.above P π C (RingEquiv.refl _) (fun _ => rfl) hv he

theorem mass [NumberField E] (A : Point E q) (hA : C.field ≤ A.field)
    (ha : A.val ∈ PrimeChart.locus P) (hπ : A.val ∘ π = B.stretch C.val) (T : Set (Vec q))
    (ht : ∀ z ∈ region p, ∃ v ∈ PrimeChart.locus P ∩ T, v ∘ π = B.stretch z)
    (F : CoeffField) [NumberField F] (hF : A.field ≤ F) :
    1 ≤ A.mass hF T * (Module.finrank ℚ E * D : ℕ) := by
  obtain ⟨u,hu,he⟩ := B.above_id P π C ha hπ
  obtain ⟨S,hS,hs⟩ := C.fiber.count
  have hsm : ∀ σ : ℂ ≃+* ℂ, (∀ a : C.field, σ (a:ℂ) = a) →
      σ ∘ (algebraMap F ℂ ∘ A.extend hF) ∈ S := by
    intro σ hσ
    rw [A.extend_val,← he]
    exact hs _ (Above.aut _ _ hu σ hσ)
  have hm (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) :
      ∃ τ : ℂ ≃+* ℂ, (∀ a : C.field, τ (a:ℂ) = a) ∧ σ ∘ τ ∘ (algebraMap F ℂ ∘ A.extend hF) ∈ T := by
    obtain ⟨v,⟨hv,hv'⟩,hπ'⟩ := ht _ (C.mem σ hσ)
    obtain ⟨w,hw,hw'⟩ := B.above P π C σ hσ hv hπ'
    obtain ⟨τ,hτ,he'⟩ := C.fiber.orbit u w hu hw
    exact ⟨τ,hτ,by rw [A.extend_val,← he,he',hw']; exact hv'⟩
  have h : 1 ≤ A.mass hF T * (Module.finrank ℚ E * S.card : ℕ) :=
    mass_of_moves C.contain (hA.trans hF) (A.extend hF) S T hsm hm
  refine h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hS)) ?_)
  unfold Point.mass Precision.LineApprox.mass
  positivity

end Box
end
end ZilberPink.BoxHilbert
