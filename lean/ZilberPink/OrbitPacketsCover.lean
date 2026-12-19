import ZilberPink.OrbitPacketsPrime
import ZilberPink.SheetReturnsField

/-!
# A covering presented over the constants

The open piece can include several complex components. A principal
open of any prime over the coefficient field has this presentation.
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Metric
open scoped Topology
noncomputable section

variable {n q d : ℕ} {π : Fin n → Fin q} {b : ℕ}

open Separation Precision.DiskMoments.FieldCover
variable {E : CoeffField} {P : PrimeChart.Spec q}

namespace CoordinateCover
variable (C : CoordinateCover π b)

structure OverField (E : CoeffField) (P : PrimeChart.Spec q) : Prop where
  piece : ∃ W : Set (Vec q), IsOpen W ∧ C.total = Affine.Zeros E P ∩ W
  generic : ∀ v, Affine.Generic E P v → v ∈ C.total

theorem overField_of_prime (I : Ideal (Affine.Poly E q)) [I.IsPrime] (p : Affine.Poly E q)
    (hp : p ∉ I) (ht : C.total = {v | (∀ f ∈ I, MvPolynomial.eval₂ (algebraMap E ℂ) v f = 0) ∧
      MvPolynomial.eval₂ (algebraMap E ℂ) v p ≠ 0}) :
    ∃ P : PrimeChart.Spec q, Affine.ideal E P = I ∧ C.OverField E P := by
  obtain ⟨P,rfl⟩ := Affine.exists_prime E I
  let W := {v : Vec q | MvPolynomial.eval₂ (algebraMap E ℂ) v p ≠ 0}
  have ho : IsOpen W := by
    simp only [W,← MvPolynomial.eval_map]
    exact isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine ⟨P,rfl,⟨W,ho,ht⟩,fun v hv => ?_⟩
  rw [ht]
  exact ⟨Affine.generic_mem E P hv,fun h => hp ((hv p).mp h)⟩

variable {C}

theorem Presented.overField (h : C.Presented E P) : C.OverField E P := ⟨h.piece,h.generic⟩

theorem OverField.subset (h : C.OverField E P) : C.total ⊆ Affine.Zeros E P := by
  obtain ⟨_,_,he⟩ := h.piece
  rw [he]
  exact inter_subset_left

theorem OverField.count (h : C.OverField E P) (y : Vec n) :
    ∃ s : Finset (Vec q), s.card ≤ b ∧ ∀ v, Affine.Generic E P v → v ∘ π = y → v ∈ s := by
  classical
  by_cases hy : y ∈ C.base
  · let t : C.base := ⟨y,hy⟩
    let s := (C.finite t).toFinset
    refine ⟨s.image Subtype.val,Finset.card_image_le.trans ?_,fun v hv he => ?_⟩
    · rw [show s.card = (C.p ⁻¹' {t}).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
      exact C.bound t
    let w : C.total := ⟨v,h.generic v hv⟩
    exact Finset.mem_image.mpr ⟨w,(C.finite t).mem_toFinset.mpr (Subtype.ext ((C.projects w).trans he)),rfl⟩
  refine ⟨∅,by simp,fun v hv he => ?_⟩
  let w : C.total := ⟨v,h.generic v hv⟩
  exact (hy (((C.projects w).trans he) ▸ (C.p w).property)).elim

variable {y : Vec d} {r : ℝ} {f : C(ball y r,C.base)}

theorem OverField.window (h : C.OverField E P) (hf : Topology.IsInducing f) (i : C.Labels f) :
    ∃ W : Set (Vec q), IsOpen W ∧ Affine.Zeros E P ∩ W ⊆ C.total ∧ ∀ t : ball y r,
      (i.val t).val ∈ W ∧ ∀ v ∈ Affine.Zeros E P ∩ W, v ∘ π = (f t).val → v = (i.val t).val := by
  obtain ⟨V,hV,he⟩ := Lift.window i C.covering.isLocalHomeomorph hf
  obtain ⟨W,hW,hw⟩ := isOpen_induced_iff.mp hV
  obtain ⟨U,hU,hu⟩ := h.piece
  refine ⟨U ∩ W,hU.inter hW,fun _ hv => hu.symm ▸ ⟨hv.1,hv.2.1⟩,fun t => ⟨?_,?_⟩⟩
  · have hv := (he t (i.val t) (congrFun i.2 t)).mpr rfl
    rw [← hw] at hv
    exact ⟨(show _ ∈ Affine.Zeros E P ∩ U from hu ▸ (i.val t).property).2,hv⟩
  rintro v ⟨hv,hv',hv''⟩ hπ
  let w : C.total := ⟨v,hu.symm ▸ ⟨hv,hv'⟩⟩
  have hmem : w ∈ V := by rw [← hw]; exact hv''
  exact congrArg Subtype.val ((he t w (Subtype.ext ((C.projects w).trans hπ))).mp hmem)

end CoordinateCover
end
end ZilberPink.SheetReturns
