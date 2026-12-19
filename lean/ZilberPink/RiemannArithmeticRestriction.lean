import ZilberPink.AAICompletion

namespace ZilberPink.Trace

open Function Set Filter
open scoped Topology
noncomputable section

variable {N E Γ : Type} [Group N] [Group E] [Group Γ] (α : Γ →* MulAut E) (i : N →* E)

/-- The parameter group preserving the image of a homomorphism. -/
def rangeStabilizer : Subgroup Γ where
  carrier := {g | ∀ x, α g x ∈ i.range ↔ x ∈ i.range}
  one_mem' := by intro x; rw [map_one]; rfl
  mul_mem' {g h} hg hh := by
    intro x
    rw [map_mul]
    exact (hg (α h x)).trans (hh x)
  inv_mem' {g} hg := by
    intro x
    have he := (hg (α g⁻¹ x)).symm
    change _ ↔ (α g * α g⁻¹) x ∈ i.range at he
    rw [← map_mul,mul_inv_cancel,map_one] at he
    exact he

namespace RangeStabilizer

variable {α i}

private def act (g : rangeStabilizer α i) (x : N) := ((g.property _).mpr (show i x ∈ i.range from ⟨x,rfl⟩)).choose

private theorem act_val (g : rangeStabilizer α i) (x : N) : i (act g x) = α g.val (i x) :=
  ((g.property _).mpr (show i x ∈ i.range from ⟨x,rfl⟩)).choose_spec

variable (hi : Injective i)

include hi in
private theorem act_inv (g : rangeStabilizer α i) (x : N) : act g⁻¹ (act g x) = x := by
  apply hi
  rw [act_val,act_val]
  change (α g.val⁻¹ * α g.val) (i x) = i x
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

private def equiv (g : rangeStabilizer α i) : MulAut N where
  toFun := act g
  invFun := act g⁻¹
  left_inv := act_inv hi g
  right_inv x := by simpa only [inv_inv] using act_inv hi g⁻¹ x
  map_mul' x y := by apply hi; simp only [act_val,map_mul]

variable (α i)

/-- Pull back the restricted action through an injective group homomorphism. -/
def action (hj : Injective i) : rangeStabilizer α i →* MulAut N where
  toFun g := equiv hj g
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply hj
    change i (act (1 : rangeStabilizer α i) x) = i x
    rw [act_val,Subgroup.coe_one,map_one]
    rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    apply hj
    change i (act (g*h) x) = i (act g (act h x))
    rw [act_val,act_val,act_val,Subgroup.coe_mul,map_mul]
    rfl

theorem action_val (hj : Injective i) (g : rangeStabilizer α i) (x : N) :
    i (action α i hj g x) = α g.val (i x) := act_val _ _

variable [TopologicalSpace Γ] [TopologicalSpace N] [TopologicalSpace E] [CompactSpace N]
    {α i} (ha : Continuous (fun t : Γ × E => α t.1 t.2)) (hc : Continuous i)
include ha hc

theorem continuous_action [T2Space E] (hj : Injective i) :
    Continuous (fun t : rangeStabilizer α i × N => action α i hj t.1 t.2) := by
  apply (hc.isClosedEmbedding hj).isEmbedding.isInducing.continuous_iff.mpr
  exact (ha.comp ((continuous_subtype_val.comp continuous_fst).prodMk (hc.comp continuous_snd))).congr
    fun x => (action_val α i hj x.1 x.2).symm

theorem isOpen [IsTopologicalGroup Γ] (ho : IsOpen (i.range : Set E)) :
    IsOpen (rangeStabilizer α i : Set Γ) := by
  apply Subgroup.isOpen_of_mem_nhds
  have he : ∀ᶠ g in 𝓝 (1 : Γ), ∀ x ∈ i.range, α g x ∈ i.range :=
    (isCompact_range hc).eventually_forall_of_forall_eventually (fun x hx =>
      ha.continuousAt.eventually (ho.eventually_mem (by change α 1 x ∈ i.range; rw [map_one]; exact hx)))
  have ht : Tendsto (fun g : Γ => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using continuous_inv.tendsto (1 : Γ)
  filter_upwards [he,ht.eventually he] with g hg hg'
  intro x
  refine ⟨fun hx => ?_,hg x⟩
  have hh := hg' (α g x) hx
  change (α g⁻¹ * α g) x ∈ i.range at hh
  rw [← map_mul,inv_mul_cancel,map_one] at hh
  exact hh

end RangeStabilizer
end
end ZilberPink.Trace
