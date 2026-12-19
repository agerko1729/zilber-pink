import ZilberPink.ComplexRational
import ZilberPink.FrameTaylorField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor

/-- Every complex embedding of the field of constants can be realized
by a field automorphism of the ambient complex numbers. -/
theorem exists_extension (L : FieldOfConstants) [NumberField L] (τ : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : L, σ (x:ℂ) = τ x := by
  let K := algebraicClosure ℚ ℂ
  haveI : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ K := ⟨⟩
  let u (f : L →+* ℂ) : L →+* K := {
    toFun := fun x => ⟨f x,mem_algebraicClosure_iff.mpr
      (IsAlgebraic.algHom f.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic x))⟩
    map_zero' := Subtype.ext (map_zero f)
    map_one' := Subtype.ext (map_one f)
    map_add' := fun _ _ => Subtype.ext (map_add f _ _)
    map_mul' := fun _ _ => Subtype.ext (map_mul f _ _) }
  letI := (u (algebraMap L ℂ)).toAlgebra
  let v := (u τ).toRatAlgHom
  let g : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective (v.liftNormal K) (AlgHom.normal_bijective ℚ K K _)
  obtain ⟨σ,hσ⟩ := extend_to_complex g.toRingEquiv
  refine ⟨σ,fun x => ?_⟩
  have he : g (algebraMap L K x) = v x := v.liftNormal_commutes K x
  exact (hσ (algebraMap L K x)).trans (congrArg (algebraMap K ℂ) he)

theorem finite_embeddings (L : FieldOfConstants) [NumberField L] : Finite (L →+* ℂ) := inferInstance

end
end ZilberPink.FrameConjugate
