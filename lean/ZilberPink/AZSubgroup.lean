import ZilberPink.AZAdjoint
import ZilberPink.AMShrink

/-!
# Restriction to the geometric matrix closure

After an initial shrink to an intermediate group, a
second finite-index restriction is again a restriction
to a finite-index overgroup of the geometric subgroup.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    {D : V.MonodromySplit hs z} {K Γ : Type*} [Field K] [Group Γ]
    {N H : Subgroup Γ} {σ : N →* Square K D.s} (A : D.AdjointExtension (insideRep σ H))

noncomputable def geometricSubgroup : Subgroup Γ := A.geometricOvergroup.map H.subtype

theorem geometricSubgroup_le : A.geometricSubgroup ≤ H := by
  rintro _ ⟨a,_,rfl⟩
  exact a.property

theorem le_geometricSubgroup (h : N ≤ H) : N ≤ A.geometricSubgroup := by
  intro a ha
  exact ⟨⟨a,h ha⟩, A.le_geometricOvergroup ha, rfl⟩

noncomputable def restrictGeometric : D.AdjointExtension (insideRep σ A.geometricSubgroup) where
  action := A.action.comp (Subgroup.inclusion A.geometricSubgroup_le)
  restricts a := A.restricts ⟨⟨a.val.val,A.geometricSubgroup_le a.val.property⟩,a.property⟩
  bracket _ := A.bracket _

theorem restrictGeometric_inClosure (h : N ≤ H) (g : A.geometricSubgroup) :
    InClosure K (range σ) (A.restrictGeometric.matrixAction g) := by
  obtain ⟨a,ha,he⟩ := g.property
  have hh := A.inClosure_of_mem_overgroup ha
  rw [insideRep_range σ H h] at hh
  change InClosure K (range σ) (A.matrixAction (Subgroup.inclusion A.geometricSubgroup_le g))
  rwa [show Subgroup.inclusion A.geometricSubgroup_le g = a from Subtype.ext he.symm]

variable [CharZero K] (R : D.moving.variation.monodromyGroup z → Square ℤ D.s)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)

include hR hl

theorem finiteIndex_geometricSubgroup (h : N ≤ H) (hf : H.FiniteIndex) : A.geometricSubgroup.FiniteIndex := by
  have hj := A.finiteIndex_geometricOvergroup R hR (hl.trans (insideRep_range σ H h).symm.subset)
  rw [Subgroup.finiteIndex_iff, geometricSubgroup, Subgroup.index_map_subtype]
  exact mul_ne_zero hj.index_ne_zero hf.index_ne_zero

theorem isOpen_geometricSubgroup [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] (h : N ≤ H) (ho : IsOpen (H : Set Γ))
    (hc : ∀ x, Continuous (fun g => A.action g x)) : IsOpen (A.geometricSubgroup : Set Γ) :=
  ho.isOpenMap_subtype_val _ (A.isOpen_geometricOvergroup R hR (hl.trans (insideRep_range σ H h).symm.subset) hc)

end ZilberPink.Coordinates.Variation.MonodromySplit.AdjointExtension
