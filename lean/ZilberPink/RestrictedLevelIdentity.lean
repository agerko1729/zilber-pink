import ZilberPink.RestrictedLevelReal
import ZilberPink.IntegralGeneric

/-! The integral points in the real identity component have finite index. -/

namespace ZilberPink.Coordinates.RationalGroup

open Function Set
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)

def integralIdentityPoints : Subgroup (RationalChange r) where
  carrier := {e | e.integral ∧ e.l ∈ realIdentityGroup G}
  one_mem' := ⟨hG.integralPoints.one_mem.1,hG.one_mem_realIdentityGroup⟩
  mul_mem' he hf := ⟨RationalChange.integral_comp he.1 hf.1,hG.mul_mem_realIdentityGroup he.2 hf.2⟩
  inv_mem' {e} he := by
    refine ⟨⟨he.1.2,he.1.1⟩,?_⟩
    rw [RationalChange.inv_l,← Matrix.inv_eq_right_inv e.lv]
    exact hG.inv_mem_realIdentityGroup he.2

theorem integralIdentityPoints_le : hG.integralIdentityPoints ≤ hG.integralPoints :=
  fun _ he => ⟨he.1,realIdentityGroup_subset he.2⟩

private theorem integral_real {e : RationalChange r} (he : e ∈ hG.integralPoints) :
    e.l ∈ realPoints G := by
  refine ⟨he.2,?_⟩
  ext i j
  obtain ⟨q,hq⟩ := e.l_rat i j
  simp [← hq]

private theorem quotient_connected {e t : RationalChange r} (he : e ∈ hG.integralPoints)
    (ht : t ∈ hG.integralPoints) (hc : t.l ∈ connectedComponentIn (realPoints G) e.l) :
    e⁻¹ * t ∈ hG.integralIdentityPoints := by
  let f := fun A : Mat r => e.v * A
  have hv := integral_real hG (hG.integralPoints.inv_mem he)
  have hm : MapsTo f (realPoints G) (realPoints G) := by
    rintro A ⟨hA,ha⟩
    refine ⟨hG.mul_mem _ hv.1 _ hA,?_⟩
    rw [show f A = (e⁻¹).l * A from rfl,Matrix.map_mul,hv.2,ha]
  have h : IsPreconnected (f '' connectedComponentIn (realPoints G) e.l) :=
    isPreconnected_connectedComponentIn.image _ (continuous_const.mul continuous_id).continuousOn
  have hp : 1 ∈ f '' connectedComponentIn (realPoints G) e.l :=
    ⟨_,mem_connectedComponentIn (integral_real hG he),e.vl⟩
  have hi := h.subset_connectedComponentIn hp
    ((image_mono (connectedComponentIn_subset _ _)).trans hm.image_subset)
  rw [hG.connectedComponentIn_realPoints] at hi
  exact ⟨(hG.integralPoints.mul_mem (hG.integralPoints.inv_mem he) ht).1,hi ⟨_,hc,rfl⟩⟩

theorem integralIdentityPoints_index : hG.integralIdentityPoints.relIndex hG.integralPoints ≠ 0 := by
  classical
  obtain ⟨F,hF,hp⟩ := hG.exists_real_component_reps
  let Γ := hG.integralPoints
  let H := hG.integralIdentityPoints.subgroupOf Γ
  letI : Finite F := hF.to_subtype
  have hs (q : Γ ⧸ H) : ∃ B : F, B.val ∈ connectedComponentIn (realPoints G) q.out.val.l := by
    obtain ⟨B,hB,hc⟩ := hp _ (integral_real hG q.out.property)
    exact ⟨⟨B,hB⟩,hc⟩
  choose f hf using hs
  have hi : Injective f := by
    intro u v he
    have hc : v.out.val.l ∈ connectedComponentIn (realPoints G) u.out.val.l := by
      rw [connectedComponentIn_eq (hf u),he,← connectedComponentIn_eq (hf v)]
      exact mem_connectedComponentIn (integral_real hG v.out.property)
    have hh : u.out⁻¹ * v.out ∈ H := quotient_connected hG u.out.property v.out.property hc
    exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hh).trans (Quotient.out_eq v))
  exact Subgroup.index_ne_zero_iff_finite.mpr (Finite.of_injective f hi)
end
end ZilberPink.Coordinates.RationalGroup
