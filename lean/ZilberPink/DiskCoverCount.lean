import ZilberPink.DiskCoverFinite
import ZilberPink.DiskMeasureRealization

/-!
# Bounding the absolute degree by counting lifts fixing a number field
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

open scoped NumberField
variable [CharZero k] [Algebra k ℂ] {E : CoeffField} [NumberField E] (e : E →+* L)

abbrev Marked := {σ : L →ₐ[k] ℂ // ∀ a : E, σ (e a) = (a : ℂ)}

theorem degree_of_marked [Finite (Marked (k:=k) e)] (φ : Marked (k:=k) e) :
    FiniteDimensional k L ∧ Module.finrank k L ≤ Module.finrank ℚ E * Nat.card (Marked (k:=k) e) := by
  classical
  let F := IntermediateField.adjoin k (Set.range e)
  let f := e.codRestrict F.toSubring (fun a => IntermediateField.subset_adjoin _ _ (Set.mem_range_self a))
  let u : (F →ₐ[k] ℂ) → (E →+* ℂ) := fun σ => σ.toRingHom.comp f
  have hu : Function.Injective u := by
    intro σ τ h
    apply IntermediateField.adjoin_algHom_ext k
    rintro _ ⟨a,rfl⟩
    exact DFunLike.congr_fun h a
  have := Finite.of_injective _ hu
  have := finite_of_embeddings (φ.1.comp F.val)
  have hF : Module.finrank k F ≤ Module.finrank ℚ E := by
    rw [← AlgHom.card k F ℂ,← NumberField.Embeddings.card E ℂ,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective u hu
  letI : Algebra F ℂ := (φ.1.comp F.val).toRingHom.toAlgebra
  letI : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq (fun b => (φ.1.commutes b).symm)
  let v : (L →ₐ[F] ℂ) → Marked (k:=k) e := fun σ =>
    ⟨σ.restrictScalars k,fun a => (σ.commutes (f a)).trans (φ.2 a)⟩
  have hv : Function.Injective v := by
    intro σ τ h
    exact AlgHom.ext fun b => DFunLike.congr_fun (congrArg Subtype.val h) b
  have := Finite.of_injective _ hv
  let ψ : L →ₐ[F] ℂ := { __ := φ.1.toRingHom, commutes' := fun _ => rfl }
  have := finite_of_embeddings ψ
  have hL : Module.finrank F L ≤ Nat.card (Marked (k:=k) e) := by
    rw [← AlgHom.card F L ℂ,← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective v hv
  refine ⟨FiniteDimensional.trans k F L,?_⟩
  rw [← Module.finrank_mul_finrank k F L]
  exact Nat.mul_le_mul hF hL

end FieldCover
end
end ZilberPink.Precision.DiskMoments
