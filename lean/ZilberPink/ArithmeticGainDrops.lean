import ZilberPink.ArithmeticGainLower
import ZilberPink.ProductOrbitDrop
import ZilberPink.PeriodExcessDrops
import ZilberPink.ABZArithmetic
import ZilberPink.NonDensity

/-!
# Testing defect drops in the arithmetic envelope on the same base

The hypothesis is that all special subvarieties are defined over
the algebraic numbers. The variation itself need not be given by
arithmetic equations. Compare the spreading arguments of Klingler
and Tayou (arXiv:2504.00865, §4) and Barroero and Dill in
*Distinguished categories and the Zilber–Pink conjecture*, §10.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

def ArithmeticSpecials : Prop :=
  ∀ Y ∈ V.data.special, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)

def BoundsDrops (Y : Subvariety B.X) : Prop :=
  ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧ ∀ Z ≤ Y, V.data.e Z < V.data.e Y → (Z : Set B.X) ⊆ D

def BoundsArithmeticDrops (Y : Subvariety B.X) : Prop :=
  ∃ D : Set B.X, IsClosed D ∧ D ⊂ (Y : Set B.X) ∧ ∀ Z ≤ Y,
    Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) → V.data.e Z < V.data.e Y → (Z : Set B.X) ⊆ D

variable {V} (h : V.ArithmeticSpecials) (hB : B.M.StableOverAlgebraics)

include h in
theorem ArithmeticSpecials.domain_envelope (Z : Subvariety B.X) : V.data.a (hB.envelope Z) = V.data.a Z := by
  obtain ⟨Y,hY,hle,hg⟩ := Data.exists_special (V.data_bounds B.smooth) Z
  have he := V.domain_eq_smooth B.smooth hle hg.symm
  exact le_antisymm ((V.domain_mono (hB.envelope_le (h _ hY) hle)).trans_eq he.symm)
    (V.domain_mono (hB.le_envelope Z))

include h in
theorem ArithmeticSpecials.generic_defect_gain (Y : Subvariety B.X) :
    ∃ E : Set B.X, IsClosed E ∧ E ⊂ (Y : Set B.X) ∧ ∀ Z ≤ Y, ¬ (Z : Set B.X) ⊆ E →
      V.data.e (hB.envelope Z) - V.data.e (hB.envelope Y) ≤ V.data.e Z - V.data.e Y := by
  obtain ⟨E,hE,hn,he⟩ := ModelObj.generic_dimension_gain hB Y
  refine ⟨E,hE,hn,fun Z hZ hD => ?_⟩
  have hd := he Z hZ hD
  simp only [source_defect_sdim,h.domain_envelope hB]
  omega

include h in
theorem ArithmeticSpecials.of_envelope {Y : Subvariety B.X}
    (hb : V.BoundsArithmeticDrops (hB.envelope Y)) : V.BoundsDrops Y := by
  obtain ⟨D,hD,hd,hsub⟩ := hb
  obtain ⟨σ,hσ⟩ := hB.exists_outside hD hd.not_ge
  obtain ⟨E,hE,he,hg⟩ := h.generic_defect_gain hB Y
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
  have hzy := hB.envelope_le (hB.envelope_defined Y) (hZ.trans (hB.le_envelope Y))
  exact Or.inr (hsub _ hzy (hB.envelope_defined _) (by omega) (hB.mapsTo_envelope Z σ (hB.le_envelope _ hx)))

end
end ZilberPink.Coordinates.Variation
