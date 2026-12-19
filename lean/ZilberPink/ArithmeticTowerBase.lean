import ZilberPink.ArithmeticTowerAction

/-!
# A fixed field for the given projected curve and its marked point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CurveProjection.Arithmetic

open RiemannCover ZilberPink.Arithmetic Trace

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

include hG hx in
theorem exists_marked_field :
    ∃ B : IntermediateField ℚ Kbar, FiniteDimensional ℚ B ∧
      ∀ E : IntermediateField ℚ Kbar, B ≤ E →
        E.fixingSubgroup ≤ RiemannCover.galoisGroup (G.planePoint x) → Model.Defined E (G.planeMark x) := by
  classical
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  letI : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points
  obtain ⟨D,hD,he⟩ := hG.arithmetic_planeModel.finite_definition (hG.planePoint_algebraic hx)
  let v (a : D) : Kbar := ⟨a.val,mem_algebraicClosure_iff.mpr (hD _ a.property)⟩
  let S := Finset.univ.image v
  let B := IntermediateField.adjoin ℚ (S : Set Kbar)
  have hb : FiniteDimensional ℚ B := IntermediateField.finiteDimensional_adjoin
    (fun a _ => Algebra.IsIntegral.isIntegral a)
  refine ⟨B,hb,fun E hE hl => Model.defined_of_pointed E _ hG.punctures (hG.planePoint_algebraic hx) hl ?_⟩
  intro σ hσ
  have ht (a : ℂ) (ha : a ∈ D) : InField E a :=
    ⟨v ⟨a,ha⟩,hE (IntermediateField.subset_adjoin ℚ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))),rfl⟩
  obtain ⟨e,h⟩ := he σ.val σ.property.2 (fun a ha => (ht a ha).fixed hσ)
  exact ⟨e,h _⟩

end ProjectiveModel.CurveProjection.Arithmetic

end
end ZilberPink.Coordinates
