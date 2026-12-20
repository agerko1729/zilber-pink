import ZilberPink.BBTLevelCoverMap
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Maps.Proper.Basic

/-! Describing the fibers over a domain by representatives of right cosets. -/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter Function PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ H : Subgroup (RationalChange r)} (h : Γ ≤ H) (D : Set (polarizedFrames w a Q))

variable (hQ : ∀ e ∈ H, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

private theorem acted_step (a : Fin r → ℤ) (B C : Mat r) (p : ℤ) :
    step a (B * C) p = B.mulVec '' step a C p := columnSpace_mul _ _ _

private def actedFrame (e : H) (B : polarizedFrames w a Q) : polarizedFrames w a Q :=
  ⟨e.val.l * B.val, by
    obtain ⟨hd,C,hC,hf⟩ := B.property
    have hr : e.val.l.map (starRingEnd ℂ) = e.val.l := by
      ext i j
      obtain ⟨c,hc⟩ := e.val.l_rat i j
      simp [←hc]
    have ht := hC.of_positive_similitude e.val.det_left_ne_zero hr
      ⟨1,zero_lt_one,fun v u => by simpa using hQ _ e.property v u⟩
    refine ⟨by rw [Matrix.det_mul];exact mul_ne_zero e.val.det_left_ne_zero hd,e.val.l * C,ht,fun p => ?_⟩
    rw [acted_step,acted_step,hf]⟩

private theorem mk_actedFrame (e : H) (B : polarizedFrames w a Q) : mk H (actedFrame hQ e B) = mk H B :=
  ((mk_eq_iff H _ _).mpr ⟨e.val,e.property,fun p => acted_step a e.val.l B.val p⟩).symm

private def rep (z : H ⧸ Γ.subgroupOf H) : H := (Quotient.out z)⁻¹

private theorem exists_rep {B C : polarizedFrames w a Q} (he : mk H B = mk H C) :
    ∃ z : H ⧸ Γ.subgroupOf H, mk Γ (actedFrame hQ (rep z) B) = mk Γ C := by
  obtain ⟨e,he,hf⟩ := (mk_eq_iff H _ _).mp he
  let f : H := ⟨e,he⟩
  let z : H ⧸ Γ.subgroupOf H := QuotientGroup.mk f⁻¹
  have hg : (f⁻¹)⁻¹ * Quotient.out z ∈ Γ.subgroupOf H := QuotientGroup.eq.mp (Quotient.out_eq z).symm
  rw [inv_inv] at hg
  let g : H := f * Quotient.out z
  have hp : g.val.comp (rep z).val = e := congrArg Subtype.val (mul_inv_cancel_right f (Quotient.out z))
  refine ⟨z,(mk_eq_iff Γ _ _).mpr ⟨g.val,hg,fun p => ?_⟩⟩
  change step a C.val p = g.val.l.mulVec '' step a ((rep z).val.l * B.val) p
  rw [acted_step,← RationalChange.comp_image,hp,hf]

include hQ in
theorem finite_fiber_reduce (hi : Γ.relIndex H ≠ 0) (y : DomainQuotient H D) :
    (reduce h D ⁻¹' {y}).Finite := by
  letI : (Γ.subgroupOf H).FiniteIndex := ⟨hi⟩
  obtain ⟨B,rfl⟩ := surjective_project y
  let f := fun z : H ⧸ Γ.subgroupOf H => mk Γ (actedFrame hQ (rep z) B.val)
  refine ((finite_range f).preimage Subtype.val_injective.injOn).subset ?_
  intro x hx
  obtain ⟨C,rfl⟩ := surjective_project x
  exact exists_rep hQ (congrArg Subtype.val hx.symm)

variable (hD : Saturated H D)

private def translated (z : H ⧸ Γ.subgroupOf H) (B : D) : D :=
  ⟨actedFrame hQ (rep z) B.val,hD _ B.property _ (mk_actedFrame hQ _ _)⟩

include hQ hD in
theorem isClosedMap_reduce (hi : Γ.relIndex H ≠ 0) : IsClosedMap (reduce h D) := by
  letI : (Γ.subgroupOf H).FiniteIndex := ⟨hi⟩
  intro U hU
  have hm := DomainQuotient.isOpenQuotientMap hQ (hD.local_of_le D le_rfl)
  apply hm.isQuotientMap.isClosed_preimage.mp
  let F (z : H ⧸ Γ.subgroupOf H) := project (Γ:=Γ) ∘ translated D hQ hD z
  have he : project (Γ:=H) ⁻¹' (reduce h D '' U) = ⋃ z, F z ⁻¹' U := by
    ext B
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨C,rfl⟩ := surjective_project x
      obtain ⟨z,hz⟩ := exists_rep (Γ:=Γ) hQ (congrArg Subtype.val he.symm)
      have ht : F z B = project C := Subtype.ext hz
      exact mem_iUnion.mpr ⟨z,show F z B ∈ U from ht.symm ▸ hx⟩
    intro hB
    obtain ⟨z,hz⟩ := mem_iUnion.mp hB
    exact ⟨F z B,hz,Subtype.ext (mk_actedFrame hQ _ _)⟩
  rw [he]
  refine isClosed_iUnion_of_finite fun z => hU.preimage ?_
  have hΓ := DomainQuotient.isOpenQuotientMap (fun e he => hQ e (h he)) (hD.local_of_le D h)
  have hu : Continuous (fun B : D => (rep z).val.l * B.val.val) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)
  exact hΓ.continuous.comp ((hu.subtype_mk _).subtype_mk _)

include hQ hD in
theorem isProperMap_reduce (hi : Γ.relIndex H ≠ 0) : IsProperMap (reduce h D) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_reduce h D,isClosedMap_reduce h D hQ hD hi,fun y => (finite_fiber_reduce h D hQ hi y).isCompact⟩

end
end ZilberPink.Coordinates.DomainQuotient
