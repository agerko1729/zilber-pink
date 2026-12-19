import Mathlib.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Products over complex embeddings

Restriction to a subfield gives equal multiplicity
to each complex embedding of that subfield.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open NumberField
open scoped NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

theorem prod_infinite (f : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, f w ^ w.mult = ∏ σ : K →+* ℂ, f (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun σ => f (InfinitePlace.mk σ))]
  apply Finset.prod_congr rfl
  intro w _
  rw [Finset.prod_congr rfl (fun σ h => congrArg f (Finset.mem_filter.mp h).2),
    Finset.prod_const,InfinitePlace.card_filter_mk_eq]

variable [Algebra K F]

private theorem card_over (φ : K →+* ℂ) :
    Nat.card {σ : F →+* ℂ // σ.comp (algebraMap K F) = φ} = Module.finrank K F := by
  classical
  letI : Algebra K ℂ := φ.toAlgebra
  let e : {σ : F →+* ℂ // σ.comp (algebraMap K F) = φ} ≃ (F →ₐ[K] ℂ) :=
    { toFun := fun σ => { __ := σ.val, commutes' := fun x => DFunLike.congr_fun σ.property x }
      invFun := fun σ => ⟨σ.toRingHom,RingHom.ext fun x => σ.commutes x⟩
      left_inv := by intro σ; rfl
      right_inv := by intro σ; rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,AlgHom.card]

theorem prod_restrict (f : (K →+* ℂ) → ℝ) :
    ∏ σ : F →+* ℂ, f (σ.comp (algebraMap K F)) = (∏ φ : K →+* ℂ, f φ)^Module.finrank K F := by
  classical
  let g := fun σ : F →+* ℂ => σ.comp (algebraMap K F)
  rw [← Finset.prod_fiberwise Finset.univ g (fun σ => f (g σ)),← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro w _
  rw [Finset.prod_congr rfl (fun σ h => congrArg f (Finset.mem_filter.mp h).2),
    Finset.prod_const,← Fintype.card_subtype,← Nat.card_eq_fintype_card,card_over]

end
end ZilberPink.Precision.LineApprox
