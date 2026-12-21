import ZilberPink.BKUCutCurveFiber

/-!
# Smooth arithmetic curves meeting a divisor

An irreducible divisor component of a closed set is met outside
any prescribed proper closed subset by an arithmetic curve leaving
the closed set. The curve is given by an equivariant open inclusion
in a closed irreducible curve of the ambient model.
-/

namespace ZilberPink.Coordinates.CutCurve

open Set Function ProjectiveModel
noncomputable section

variable {B : ModelObj} {Y : Subvariety B.X}

/-- No field of definition is required for the divisor, the closed
set containing it, or the closed subset to be avoided. -/
theorem exists_curve (hb : B.M.StableOverAlgebraics) (hd : sdim Y + 1 = sdim (whole B.X))
    {S D : Set B.X} (hS : IsClosed S) (hY : Y ∈ maximalMembers (inside S))
    (hD : IsClosed D) (hn : ¬ (Y : Set B.X) ⊆ D) :
    ∃ (Z : Subvariety B.X) (L : Spread.OpenModel B hb Z) (x u : L.obj.X),
      Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) ∧ sdim Z = 1 ∧
      L.val x ∈ (Y : Set B.X) \ D ∧ L.val u ∉ S := by
  letI := B.M.noetherian
  obtain ⟨E,hE,he,hsub⟩ := exists_component_isolation hS hY
  have hnot : ¬ (Y : Set B.X) ⊆ D ∪ E := fun h =>
    (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 D E hD hE h).elim hn he
  obtain ⟨Z,t,ha,hz,hg,ht,htY,htD,htZ⟩ := exists_component hb hd (hD.union hE) hnot
  have hZS : ¬ (Z : Set B.X) ⊆ S := by
    intro h
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2 Y E
      Y.isClosed hE (h.trans hsub) with h | h
    · exact htZ h
    exact htD (.inr (h ht))
  have hact (σ : ArithmeticAut) : MapsTo (hb.act σ) (Z : Set B.X) Z :=
    fun x h => (hb.image_eq_of_definedOverAlgebraics ha σ).subset ⟨x,h,rfl⟩
  let L : Spread.OpenModel B hb Z :=
    ⟨B.M.goodCoordinates Z (Order.height Z).toNat, B.M.isOpen_goodCoordinates _ _,
      ⟨t,hg,ht⟩, fun σ x h => ⟨hb.mapsTo_goodCoordinates hact _ σ h.1,hact σ h.2⟩,inter_subset_left⟩
  obtain ⟨v,hv,hvL,hvS⟩ := Z.isIrreducible.2 L.U _ L.isOpen hS.isOpen_compl
    ⟨t,ht,hg⟩ (not_subset.mp hZS)
  exact ⟨Z,L,⟨t,hg,ht⟩,⟨v,hvL,hv⟩,ha,hz,⟨htY,fun h => htD (.inl h)⟩,hvS⟩

end
end ZilberPink.Coordinates.CutCurve
