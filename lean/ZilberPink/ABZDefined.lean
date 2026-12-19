import ZilberPink.ABZAction
import ZilberPink.ArithmeticClosure

/-!
# Descent of the image and the exceptional set
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
    (hf : M.RegularInCharts N f) (hM : M.StableOverAlgebraics) (hN : N.StableOverAlgebraics)
    (he : ∀ σ x, f (hM.act σ x) = hN.act σ (f x))
    {Y : Subvariety X} (hY : Chow.DefinedOverAlgebraics M.chow (Y : Set X))

include he hY

theorem imageClosure_defined : Chow.DefinedOverAlgebraics N.chow (hf.imageClosure Y : Set T) := by
  apply (hN.definedOverAlgebraics_iff_invariant (hf.imageClosure Y).isClosed).mpr
  intro σ
  have h := hf.imageClosure_action (hM.act σ) (hN.act σ) (fun x => (he σ x).symm) Y
  have hj : subvarietyAction (hM.act σ) Y = Y := SetLike.coe_injective (hM.image_eq_of_definedOverAlgebraics hY σ)
  rw [hj] at h
  exact congrArg (fun Z : Subvariety T => (Z : Set T)) h.symm

theorem exceptional_defined : Chow.DefinedOverAlgebraics M.chow (hf.exceptional Y) := by
  apply (hM.definedOverAlgebraics_iff_invariant (show IsClosed (hf.exceptional Y) from isClosed_closure)).mpr
  intro σ
  have hj : subvarietyAction (hM.act σ) Y = Y := SetLike.coe_injective (hM.image_eq_of_definedOverAlgebraics hY σ)
  rw [hf.exceptional_action (hM.act σ) (hN.act σ) (fun x => (he σ x).symm) Y,hj]

include hf in
theorem inverse_inter_defined {U : Subvariety T} (hU : Chow.DefinedOverAlgebraics N.chow (U : Set T)) :
    Chow.DefinedOverAlgebraics M.chow ((Y : Set X) ∩ f ⁻¹' (U : Set T)) := by
  apply (hM.definedOverAlgebraics_iff_invariant (Y.isClosed.inter (U.isClosed.preimage hf.continuous))).mpr
  intro σ
  ext y
  obtain ⟨x,rfl⟩ := (hM.act σ).surjective y
  rw [(hM.act σ).injective.mem_set_image]
  change (x ∈ (Y : Set X) ∧ f x ∈ (U : Set T)) ↔ (hM.act σ x ∈ (Y : Set X) ∧ f (hM.act σ x) ∈ (U : Set T))
  rw [he]
  have h₁ : hM.act σ x ∈ (Y : Set X) ↔ x ∈ (Y : Set X) := by
    conv_lhs => rw [← hM.image_eq_of_definedOverAlgebraics hY σ]
    exact (hM.act σ).injective.mem_set_image
  have h₂ : hN.act σ (f x) ∈ (U : Set T) ↔ f x ∈ (U : Set T) := by
    conv_lhs => rw [← hN.image_eq_of_definedOverAlgebraics hU σ]
    exact (hN.act σ).injective.mem_set_image
  rw [h₁,h₂]

end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
