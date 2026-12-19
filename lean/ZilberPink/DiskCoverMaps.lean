import ZilberPink.DiskCoverRing

/-!
# Field embeddings and tuples with exactly the generic relations
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Affine
open FunctionField MvPolynomial
variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

def restrict (σ : Ext E P →+* ℂ) (he : ∀ a, σ (constants E P a) = (a:ℂ)) : Ring E P →ₐ[E] ℂ :=
  { __ := σ.comp (up E P), commutes' := he }

theorem generic_map (σ : Ext E P →+* ℂ) (he : ∀ a, σ (constants E P a) = (a:ℂ)) :
    Generic E P (σ ∘ point E P) :=
  (generic_iff E P (restrict E P σ he)).mpr (σ.injective.comp (IsFractionRing.injective _ _))

theorem map_ext (σ τ : Ext E P →+* ℂ) (he : ∀ a, σ (constants E P a) = (a:ℂ))
    (hf : ∀ a, τ (constants E P a) = (a:ℂ)) (h : σ ∘ point E P = τ ∘ point E P) : σ = τ := by
  let u := restrict E P σ he
  let v := restrict E P τ hf
  have he' : u ∘ coord E P = v ∘ coord E P := h
  refine IsFractionRing.ringHom_ext (A:=Ring E P) fun p => ?_
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective p
  change u (mk E P t) = v (mk E P t)
  rw [← eval_coords,← eval_coords,he']

theorem map_of_generic {v : Vec q} (hv : v ∈ PrimeChart.locus P) (hg : Generic E P v) :
    ∃ σ : Ext E P →+* ℂ, (∀ a, σ (constants E P a) = (a:ℂ)) ∧ σ ∘ point E P = v := by
  obtain ⟨ψ,rfl⟩ := exists_ev E P hv
  have hi : Function.Injective ψ.toRingHom := (generic_iff E P ψ).mp hg
  refine ⟨IsFractionRing.lift hi,fun a => ?_,funext fun j => ?_⟩
  · exact (IsFractionRing.lift_algebraMap hi _).trans (ψ.commutes a)
  exact IsFractionRing.lift_algebraMap hi _

variable (π : Fin n → Fin q)

def scalar (hi : Function.Injective (proj E P π)) : K n →+* Ext E P :=
  IsFractionRing.lift (g:=(up E P).comp (proj E P π)) ((IsFractionRing.injective _ _).comp hi)

theorem scalar_eq (hi : Function.Injective (proj E P π)) (a : ZPoly n) :
    scalar E P π hi (incl n a) = up E P (proj E P π a) := IsFractionRing.lift_algebraMap _ _

variable [Algebra (K n) (Ext E P)]

def Projects : Prop := ∀ a, algebraMap (K n) (Ext E P) (incl n a) = up E P (proj E P π a)

theorem Projects.point {π : Fin n → Fin q} (h : Projects E P π) (i : Fin n) :
    algebraMap (K n) (Ext E P) (coordinate i) = point E P (π i) := by
  rw [coordinate,h,proj,eval₂Hom_X']
  rfl

end Affine
end FieldCover
end
end ZilberPink.Precision.DiskMoments
