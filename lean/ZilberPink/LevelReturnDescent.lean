import ZilberPink.ArithmeticTowerBase
import ZilberPink.LevelReturnIndex
import ZilberPink.AACAlphabet

/-!
# Polynomial degree of the field of a finite monodromy cover

The constants depend only on the pointed arithmetic curve.
The degree estimate uses the order of the image of the finite
representation. It requires no stability of the character in
characteristic zero.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

include hG hx in
theorem polynomial_kernel_cover :
    ∃ C t : ℕ, ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
      (ρ : M.LoopCompletion x →* H), Continuous ρ →
      ∃ (E : SubfieldQ) (_ : FiniteDimensional ℚ E) (L : G.planeModel.Tower (M.point x)),
        finrank ℚ E ≤ C * Nat.card ρ.range ^ t ∧ (∀ a ∈ P, InField E a) ∧
        E.fixingSubgroup ≤ (hG.inclusion hx).range ∧
        (∀ g : hG.galoisGroup hx, hG.inclusion hx g ∈ E.fixingSubgroup → ∀ a, ρ (hG.galoisAction hx g a) = ρ a) ∧
        L.Realizes ρ ∧ Model.Defined E (G.planeMark x) ∧ Model.Defined E L.u ∧ Model.Defined (M:=Model.of L.A.joint) E L.u := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  obtain ⟨B,hB,hb⟩ := hG.exists_marked_field hx
  let a (v : P) : Kbar := ⟨v.val,mem_algebraicClosure_iff.mpr (hG.punctures _ v.2)⟩
  let D := IntermediateField.adjoin ℚ (range a)
  letI := hB
  haveI : FiniteDimensional ℚ D := IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let A := B ⊔ D
  obtain ⟨S,hS,hs⟩ := M.finite_alphabet G.smooth.smooth (M.point x)
  let f := hG.inclusion hx
  have hi : Injective f := Subtype.val_injective.comp Subtype.val_injective
  have ho : IsOpenMap f := (RiemannCover.isOpen_galoisGroup hG.punctures (hG.planePoint_algebraic hx)).isOpenMap_subtype_val.comp
    (hG.isOpen_galoisGroup hx).isOpenMap_subtype_val
  let α := hG.galoisAction hx
  have ha := hG.continuous_galoisAction_apply hx
  have hα (w : M.Loops x) : Continuous (fun g => α g (eta _ w)) :=
    (hG.continuous_galoisAction hx).comp (f:=fun g : hG.galoisGroup hx => (g,eta _ w))
      (continuous_id.prodMk continuous_const)
  refine ⟨f.range.index * A.fixingSubgroup.index,S.ncard,?_⟩
  intro H _ _ _ _ ρ hc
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
  have hm := hb E (le_sup_left.trans h₁) (fun g hg => by obtain ⟨k,rfl⟩ := h₂ hg; exact k.val.property)
  obtain ⟨L,hL,hu,hj⟩ := hG.exists_kernel_cover hx ρ E hc h₂ (fun g hg a => by rw [h₃ g hg a])
  refine ⟨E,hE,L,?_,?_,h₂,h₃,hL,hm,hu,hj hm⟩
  · rw [hd]
    apply Subgroup.index_inf_le.trans
    rw [U.index_map_of_injective hi]
    have ht := LevelReturn.fixed_index α ρ hc ha hs hS
    calc
      _ ≤ (Nat.card ρ.range ^ S.ncard * f.range.index) * A.fixingSubgroup.index := by gcongr
      _ = _ := by ring
  exact fun v hv => ⟨a ⟨v,hv⟩,(le_sup_right.trans h₁) (IntermediateField.subset_adjoin ℚ _ (mem_range_self _)),rfl⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
