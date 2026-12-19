import ZilberPink.SheetReturnsAtlas
import ZilberPink.DiskFineRealization

/-!
# Arithmetic presentations of open affine covers

The total space is an open part of the zeros of the contracted
equations, contained in one complex prime. The generic points over
the constants belong to this open part.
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

structure Presented (E : CoeffField) (P : PrimeChart.Spec q) : Prop where
  piece : ∃ W : Set (Vec q), IsOpen W ∧ C.total = Affine.Zeros E P ∩ W
  prime : C.total ⊆ PrimeChart.locus P
  generic : ∀ v, Affine.Generic E P v → v ∈ C.total

theorem presented_of_equations {p : MvPolynomial (Fin q) E} (hp : p ∉ Affine.ideal E P)
    (he : Affine.Zeros E P = PrimeChart.locus P)
    (ht : C.total = PrimeChart.locus P ∩ {v | MvPolynomial.eval₂ (algebraMap E ℂ) v p ≠ 0}) : C.Presented E P := by
  let W := {v : Vec q | MvPolynomial.eval₂ (algebraMap E ℂ) v p ≠ 0}
  have ho : IsOpen W := by
    simp only [W,← MvPolynomial.eval_map]
    exact isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine ⟨⟨W,ho,he.symm ▸ ht⟩,ht ▸ inter_subset_left,fun v hv => ?_⟩
  rw [ht,← he]
  exact ⟨Affine.generic_mem E P hv,fun h => hp ((hv p).mp h)⟩

variable {C}

theorem Presented.count (h : C.Presented E P) (y : Vec n) :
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

theorem Presented.window (h : C.Presented E P) (hf : Topology.IsInducing f) (i : C.Labels f) :
    ∃ W : Set (Vec q), IsOpen W ∧ ∀ t : ball y r,
      (i.val t).val ∈ W ∧ ∀ v ∈ Affine.Zeros E P ∩ W, v ∘ π = (f t).val → v = (i.val t).val := by
  obtain ⟨V,hV,he⟩ := Lift.window i C.covering.isLocalHomeomorph hf
  obtain ⟨W,hW,hw⟩ := isOpen_induced_iff.mp hV
  obtain ⟨U,hU,hu⟩ := h.piece
  refine ⟨U ∩ W,hU.inter hW,fun t => ⟨?_,?_⟩⟩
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
