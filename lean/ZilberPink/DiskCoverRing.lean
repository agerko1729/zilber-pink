import ZilberPink.DiskCoverLocus
import ZilberPink.DiskLiftGeneric

/-!
# Coordinate algebra over the given constants and the projected parameters
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Affine
open FunctionField MvPolynomial
variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

def Ring := Poly E q ⧸ ideal E P
instance : CommRing (Ring E P) := inferInstanceAs (CommRing (Poly E q ⧸ ideal E P))
instance : IsDomain (Ring E P) := inferInstanceAs (IsDomain (Poly E q ⧸ ideal E P))
instance : Algebra E (Ring E P) := inferInstanceAs (Algebra E (Poly E q ⧸ ideal E P))
abbrev Ext := FractionRing (Ring E P)
def mk : Poly E q →ₐ[E] Ring E P := Ideal.Quotient.mkₐ E (ideal E P)
def coord : Fin q → Ring E P := mk E P ∘ X
def up : Ring E P →+* Ext E P := algebraMap (Ring E P) (Ext E P)
def point : Fin q → Ext E P := up E P ∘ coord E P
def constants : E →+* Ext E P := (up E P).comp (algebraMap E (Ring E P))

theorem eval_coords (σ : Ring E P →ₐ[E] ℂ) (p : Poly E q) :
    eval₂ (algebraMap E ℂ) (σ ∘ coord E P) p = σ (mk E P p) :=
  AlgHom.congr_fun (aeval_unique (σ.comp (mk E P))).symm p

theorem generic_iff (σ : Ring E P →ₐ[E] ℂ) :
    Generic E P (σ ∘ coord E P) ↔ Function.Injective σ := by
  constructor
  · intro h
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective (I:=ideal E P) x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h p).mp ((eval_coords E P σ p).trans hx))
  intro h p
  rw [eval_coords,map_eq_zero_iff σ h]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem exists_ev {v : Vec q} (hv : v ∈ PrimeChart.locus P) :
    ∃ σ : Ring E P →ₐ[E] ℂ, σ ∘ coord E P = v := by
  let f : Poly E q →ₐ[E] ℂ := aeval v
  have h (p) (hp : p ∈ ideal E P) : f p = 0 := eval_ideal E P hv hp
  refine ⟨Ideal.Quotient.liftₐ _ f h,funext fun i => ?_⟩
  exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp _ f h) (X i)).trans (aeval_X _ _)

variable (π : Fin n → Fin q)

def proj : ZPoly n →+* Ring E P := eval₂Hom (Int.castRingHom _) (coord E P ∘ π)

theorem eval_proj (σ : Ring E P →+* ℂ) (p : ZPoly n) :
    σ (proj E P π p) = eval (σ ∘ coord E P ∘ π) (cast n p) := by
  unfold proj DiskObstruction.cast
  rw [eval_map,coe_eval₂Hom,eval₂_comp_left σ,show σ.comp (Int.castRingHom _) = Int.castRingHom ℂ from Subsingleton.elim _ _]

theorem projection_injective {U : Set (Vec n)} (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ z ∈ U, ∃ v ∈ PrimeChart.locus P, v ∘ π = z) : Function.Injective (proj E P π) := by
  refine (injective_iff_map_eq_zero (proj E P π)).mpr fun p hp => ?_
  by_contra hn
  have hi : Function.Injective (cast n) := map_injective (Int.castRingHom ℂ) Int.cast_injective
  have he : cast n p ≠ 0 := fun hh => hn (hi (hh.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := hne
  obtain ⟨t,ht,ht'⟩ := ((PrimeChart.frequently_eval_ne he z).and_eventually (ho.mem_nhds hz)).exists
  obtain ⟨v,hv,hv'⟩ := h t ht'
  obtain ⟨σ,hσ⟩ := exists_ev E P hv
  have he' : σ.toRingHom ∘ coord E P ∘ π = t := by
    change (σ ∘ coord E P) ∘ π = t
    rwa [hσ]
  exact ht (by rw [← he',← eval_proj,hp,map_zero])

end Affine
end FieldCover
end
end ZilberPink.Precision.DiskMoments
