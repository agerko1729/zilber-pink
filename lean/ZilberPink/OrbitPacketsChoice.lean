import ZilberPink.OrbitPacketsGeneric
import ZilberPink.BoxHilbertMarked

/-!
# Simultaneous return mass on a transitive arithmetic fiber
-/

namespace ZilberPink.BoxHilbert

open Precision Precision.DiskMoments Coordinates Precision.DiskMoments.FieldCover
open Separation (CoeffField)
noncomputable section
variable {n q : ℕ} {E : CoeffField}

theorem Choice.packet [NumberField E] {R : Type} [CommRing R] {ρ : Poly E n →+* R}
    {D : ℕ} {x : Fin q → R} {p : Poly E n} (C : Choice ρ D x p) {u : R →+* ℂ} (hu : Above ρ C.φ u) :
    ∃ A : Point E q, C.field ≤ A.field ∧ Module.finrank ℚ A.field ≤ Module.finrank ℚ C.field * D ∧
      A.val = u ∘ x ∧ ∀ (F : CoeffField) [NumberField F] (hF : A.field ≤ F) (T : Set (Vec q)),
        (∀ σ : ℂ ≃+* ℂ, (∀ a : E, σ (a:ℂ) = a) →
          ∃ w, Above ρ C.φ w ∧ σ ∘ w ∘ x ∈ T) →
        1 ≤ A.mass hF T * (Module.finrank ℚ E * D : ℕ) := by
  obtain ⟨S,hS,hs⟩ := C.fiber.count
  have hh : ∀ σ : ℂ ≃+* ℂ, (∀ a : C.field, σ (a:ℂ) = a) → σ ∘ u ∘ x ∈ S :=
    fun σ hσ => hs _ (Above.aut _ _ hu σ hσ)
  obtain ⟨J,hJ,h,hv,hd⟩ := LineApprox.LocalPacket.Cluster.Curve.field_of_orbit hh
  let A : Point E q := ⟨J,hJ,C.contain.trans h,fun i => ⟨u (x i),hv i⟩⟩
  refine ⟨A,h,hd.trans (Nat.mul_le_mul_left _ hS),rfl,fun F _ hF T hT => ?_⟩
  have he : algebraMap F ℂ ∘ A.extend hF = u ∘ x := A.extend_val hF
  have hm (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) :
      ∃ τ : ℂ ≃+* ℂ, (∀ a : C.field, τ (a:ℂ) = a) ∧ σ ∘ τ ∘ (algebraMap F ℂ ∘ A.extend hF) ∈ T := by
    obtain ⟨w,hw,hw'⟩ := hT σ hσ
    obtain ⟨τ,hτ,he'⟩ := C.fiber.orbit u w hu hw
    exact ⟨τ,hτ,by rwa [he,he']⟩
  have h' : 1 ≤ A.mass hF T * (Module.finrank ℚ E * S.card : ℕ) :=
    mass_of_moves C.contain (h.trans hF) (A.extend hF) S T (by rw [he]; exact hh) hm
  refine h'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hS)) ?_)
  unfold Point.mass LineApprox.mass
  positivity

namespace Box
variable (B : Box E n) (P : PrimeChart.Spec q) (π : Fin n → Fin q)

variable {p : Poly E n} {D : ℕ}
  (C : Choice (B.proj P π) D (Affine.coord E P) p)

theorem above_zeros (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) {v : Vec q}
    (hv : v ∈ Affine.Zeros E P) (he : v ∘ π = B.stretch (σ ∘ C.val)) :
    ∃ u, Above (B.proj P π) C.φ u ∧ σ ∘ u ∘ Affine.coord E P = v := by
  obtain ⟨u,hu⟩ := Affine.ev_zeros E P hv
  refine ⟨σ.symm.toRingHom.comp u.toRingHom,RingHom.ext fun g => ?_,funext fun i => ?_⟩
  · apply σ.injective
    change σ (σ.symm (u (B.proj P π g))) = σ (C.φ g:ℂ)
    rw [σ.apply_symm_apply,map_proj,← Function.comp_assoc,hu,he,shrink_stretch,C.eval σ hσ]
  exact (σ.apply_symm_apply _).trans (congrFun hu i)

end Box
end
end ZilberPink.BoxHilbert
