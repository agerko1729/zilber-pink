import ZilberPink.OrbitLineDensity
import ZilberPink.OrbitLineClosed
import ZilberPink.OrbitPacketsCover
import ZilberPink.CoverReturnMass

/-!
# Every complex point above the base is in the covering

The covering contains the generic points and has finite fibers.
Its fiber above a base point therefore contains every conjugate of a
lift by an automorphism fixing the constants and that base point.
-/

namespace ZilberPink.Precision.DiskMoments.FieldCover.Affine

open Coordinates Separation MvPolynomial Set
noncomputable section

variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

theorem eval_aut (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) (v : Vec q) (p : Poly E q) :
    eval₂ (algebraMap E ℂ) (σ ∘ v) p = σ (eval₂ (algebraMap E ℂ) v p) := by
  have h := eval₂_comp_left σ.toRingHom (algebraMap E ℂ) v p
  rw [show σ.toRingHom.comp (algebraMap E ℂ) = algebraMap E ℂ from RingHom.ext hσ] at h
  exact h.symm

theorem Generic.aut {v : Vec q} (h : Generic E P v) (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) :
    Generic E P (σ ∘ v) := by
  intro p
  rw [eval_aut E σ hσ,map_eq_zero_iff σ σ.injective]
  exact h p

end
end ZilberPink.Precision.DiskMoments.FieldCover.Affine

namespace ZilberPink.SheetReturns

open Coordinates Set Metric
open scoped Topology
noncomputable section

variable {n q d : ℕ} {π : Fin n → Fin q} {b : ℕ}

open Precision Precision.DiskMoments.FieldCover Separation
namespace CoordinateCover
variable {C : CoordinateCover π b} {E : CoeffField} {P : PrimeChart.Spec q}

theorem OverField.total_iff [NumberField E] (h : C.OverField E P) (v : Vec q) :
    v ∈ C.total ↔ v ∈ Affine.Zeros E P ∧ v ∘ π ∈ C.base := by
  constructor
  · intro hv
    let t : C.total := ⟨v,hv⟩
    exact ⟨h.subset hv,(C.projects t) ▸ (C.p t).property⟩
  rintro ⟨hv,hy⟩
  exact C.mem_of_closure (closure_mono h.generic (Affine.zeros_subset_closure_generic E P hv)) hy

theorem OverField.fiberBound [NumberField E] (h : C.OverField E P) {v : Vec q} (hv : v ∈ C.total) (z : ℂ) :
    Locus.MaximalSystem.FiberBound E z (v ∘ π) v b := by
  classical
  obtain ⟨hv,hy⟩ := (h.total_iff v).mp hv
  let t : C.base := ⟨v ∘ π,hy⟩
  let s := (C.finite t).toFinset
  refine ⟨s.image Subtype.val,Finset.card_image_le.trans ?_,fun σ hσ _ he => ?_⟩
  · rw [show s.card = (C.p ⁻¹' {t}).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    exact C.bound t
  have hf : σ ∘ v ∈ Affine.Zeros E P := by
    intro p hp
    rw [Affine.eval_aut E σ hσ,hv p hp,map_zero]
  let w : C.total := ⟨σ ∘ v,(h.total_iff _).mpr ⟨hf,he.symm ▸ hy⟩⟩
  exact Finset.mem_image.mpr ⟨w,(C.finite t).mem_toFinset.mpr (Subtype.ext ((C.projects w).trans he)),rfl⟩

end CoordinateCover
end
end ZilberPink.SheetReturns
