import ZilberPink.ArithmeticGainFinite

/-!
# Positive-dimensional drops on arithmetic envelopes

For a nonarithmetic input the envelope of a strict drop has
positive dimension away from the proper exceptional locus.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

def BoundsPositiveDrops (Y : Subvariety B.X) : Prop :=
  ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧ ∀ Z ≤ Y,
    0 < sdim Z → V.data.e Z < V.data.e Y → (Z : Set B.X) ⊆ D

variable {V} {Y : Subvariety B.X}

theorem BoundsDrops.positive (h : V.BoundsDrops Y) : V.BoundsPositiveDrops Y := by
  obtain ⟨E,hE,hn,he⟩ := h
  exact ⟨E,hE,hn,fun Z hz _ => he Z hz⟩

/-- The threshold is the increase of dimension of the given input.
Only arithmetic subvarieties at or above that dimension are tested. -/
theorem ArithmeticSpecials.of_gain (h : V.ArithmeticSpecials) (hB : B.M.StableOverAlgebraics)
    {D : Set B.X} (hD : IsClosed D) (hd : ¬ (hB.envelope Y : Set B.X) ⊆ D)
    (hsub : ∀ Z ≤ hB.envelope Y, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      sdim (hB.envelope Y) - sdim Y ≤ sdim Z → V.data.e Z < V.data.e (hB.envelope Y) → (Z : Set B.X) ⊆ D) :
    V.BoundsDrops Y := by
  obtain ⟨σ,hσ⟩ := hB.exists_outside hD hd
  obtain ⟨E,hE,he,hg⟩ := ModelObj.generic_dimension_gain hB Y
  let F := hB.act σ ⁻¹' D
  have hf : IsClosed F := hD.preimage (hB.act σ).continuous
  have hn : ¬ (Y : Set B.X) ⊆ F := fun h => hσ (image_subset_iff.mpr h)
  let K := (Y : Set B.X) ∩ (E ∪ F)
  have hk : K ⊂ (Y : Set B.X) := by
    refine lt_of_le_of_ne inter_subset_left fun hh => ?_
    obtain ⟨x,hx,hu,hv⟩ := Y.isIrreducible.2 _ _ hE.isOpen_compl hf.isOpen_compl
      (not_subset.mp he.not_ge) (not_subset.mp hn)
    exact (hh.ge hx).2.elim hu hv
  refine ⟨K,Y.isClosed.inter (hE.union hf),hk,fun Z hZ ht x hx => ⟨hZ hx,?_⟩⟩
  by_cases h' : (Z : Set B.X) ⊆ E
  · exact Or.inl (h' hx)
  have hl := hg Z hZ h'
  have hp : 0 ≤ sdim Z := Int.natCast_nonneg _
  have hzy := hB.envelope_le (hB.envelope_defined Y) (hZ.trans (hB.le_envelope Y))
  have he' : V.data.e (hB.envelope Z) < V.data.e (hB.envelope Y) := by
    simp only [source_defect_sdim,h.domain_envelope hB] at ht ⊢
    omega
  exact Or.inr (hsub _ hzy (hB.envelope_defined _) (by omega) he' (hB.mapsTo_envelope Z σ (hB.le_envelope _ hx)))

theorem ArithmeticSpecials.of_positive_envelope (h : V.ArithmeticSpecials) (hB : B.M.StableOverAlgebraics)
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) (hb : V.BoundsPositiveDrops (hB.envelope Y)) :
    V.BoundsDrops Y := by
  obtain ⟨D,hD,hd,hsub⟩ := hb
  have ht : Y < hB.envelope Y := lt_of_le_of_ne (hB.le_envelope Y)
    (fun he => hn (he.symm ▸ hB.envelope_defined Y))
  have hu := sdim_strictMono B.smooth.1 ht
  exact h.of_gain hB hD hd.not_ge (fun Z hZ _ hl => hsub Z hZ (by omega))

end
end ZilberPink.Coordinates.Variation
