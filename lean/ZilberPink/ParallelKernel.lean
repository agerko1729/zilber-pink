import ZilberPink.LevelReturnKernel

/-!
# Kernel fields with a prescribed base field and generator bound
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

include hG hx in
theorem kernel_of_parameters (A : SubfieldQ) [FiniteDimensional ℚ A] (hp : ∀ a ∈ P, InField A a)
    (hA : A.fixingSubgroup ≤ (hG.inclusion hx).range) (hb : Model.Defined A (G.planeMark x))
    {S : Set (M.Loops x)} (hS : S.Finite) (hs : Submonoid.closure S = ⊤)
    {H : Type} [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
    (ρ : M.LoopCompletion x →* H) (hc : Continuous ρ) :
    ∃ K : hG.KernelAt hx ρ, A ≤ K.E ∧ finrank ℚ K.field ≤ finrank ℚ A * Nat.card ρ.range ^ S.ncard := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  let f := hG.inclusion hx
  have hi : Injective f := Subtype.val_injective.comp Subtype.val_injective
  have ho : IsOpenMap f := (RiemannCover.isOpen_galoisGroup hG.punctures (hG.planePoint_algebraic hx)).isOpenMap_subtype_val.comp
    (hG.isOpen_galoisGroup hx).isOpenMap_subtype_val
  let α := hG.galoisAction hx
  have ha := hG.continuous_galoisAction_apply hx
  have hα (w : M.Loops x) : Continuous (fun g => α g (eta _ w)) :=
    (hG.continuous_galoisAction hx).comp (f:=fun g : hG.galoisGroup hx => (g,eta _ w))
      (continuous_id.prodMk continuous_const)
  let U := LevelReturn.fixed α ρ
  have hU : IsOpen (U : Set (hG.galoisGroup hx)) := LevelReturn.isOpen_fixed α ρ hc ha hs hα hS
  obtain ⟨E,hE,he,hd⟩ := field_of_open (U.map f ⊓ A.fixingSubgroup) ((ho _ hU).inter A.fixingSubgroup_isOpen)
  have h₁ : A ≤ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,IntermediateField.le_iff_le,he]
    exact inf_le_right
  have h₂ : E.fixingSubgroup ≤ f.range := by
    rw [he]
    rintro _ ⟨⟨g,_,rfl⟩,_⟩
    exact ⟨g,rfl⟩
  have h₃ (g) (h : f g ∈ E.fixingSubgroup) : ∀ a, ρ (α g a) = ρ a := by
    obtain ⟨k,hk,hk'⟩ := (he ▸ h).1
    exact hi hk' ▸ hk
  letI := hE
  have hm {z} (h : InField A z) : InField E z := by
    obtain ⟨b,hb,he⟩ := h
    exact ⟨b,h₁ hb,he⟩
  have ht : Model.Defined E (G.planeMark x) := by
    obtain ⟨h,F,hF,he⟩ := hb
    exact ⟨fun i => hm (h i),F,fun p hp e => hm (hF p hp e),he⟩
  obtain ⟨L,hL,hu,hj⟩ := hG.exists_kernel_cover hx ρ E hc h₂ (fun g hg a => by rw [h₃ g hg a])
  let K : hG.KernelAt hx ρ := ⟨E,L,hL,fun z hz => hm (hp z hz),h₂,h₃,ht,hu,hj ht⟩
  refine ⟨K,h₁,(LevelReturn.finrank_embedded E).le.trans ?_⟩
  have hne : (U.map f).relIndex f.range ≠ 0 := by
    intro h
    have hz : (U.map f).index = 0 := Subgroup.index_eq_zero_of_relIndex_eq_zero h
    have hz' : (U.map f ⊓ A.fixingSubgroup).index ≤ (U.map f).index * A.fixingSubgroup.index := Subgroup.index_inf_le
    rw [hz,zero_mul,← hd] at hz'
    exact (finrank_pos : 0 < finrank ℚ E).not_ge hz'
  have hidx : (U.map f).relIndex f.range = U.index := by
    rw [← Subgroup.index_comap,Subgroup.comap_map_eq_self_of_injective hi]
  rw [hd,← Subgroup.relIndex_mul_index (inf_le_right : U.map f ⊓ A.fixingSubgroup ≤ A.fixingSubgroup),
    Subgroup.inf_relIndex_right,← A.finrank_eq_fixingSubgroup_index,mul_comm]
  have hle := Subgroup.relIndex_le_of_le_right hA hne
  exact Nat.mul_le_mul_left _ (hle.trans (hidx.le.trans (LevelReturn.fixed_index α ρ hc ha hs hS)))

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
