import ZilberPink.CodimensionTestPeriod
import ZilberPink.ArithmeticGainFinite

/-!
# Arithmetic subvarieties in the bounded-codimension test

If every special subvariety has arithmetic equations,
passing to arithmetic envelopes does not increase the
generic orbit dimension. Off an exceptional closed
subset relative source codimension cannot increase.
-/

namespace ZilberPink.Coordinates.CodimensionTest

open Set
noncomputable section
variable {A : ModelObj} {r d : ℕ} (V : Variation A.M r) (Y : Subvariety A.X)

def ArithmeticBound (d : ℕ) : Prop :=
  ∃ D : Set A.X, IsClosed D ∧ ¬ (Y : Set A.X) ⊆ D ∧
    ∀ Z ≤ Y, Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X) →
      sdim Y ≤ sdim Z + d → V.data.e Z < V.data.e Y → (Z : Set A.X) ⊆ D

def arithmeticInside : Set (Subvariety A.X) :=
  {Z | Z ≤ Y ∧ Chow.DefinedOverAlgebraics A.M.chow (Z : Set A.X)}

variable {V Y}

theorem Bound.arithmetic (h : Bound V d Y) : ArithmeticBound V Y d := by
  obtain ⟨D,hD,hn,he⟩ := h
  exact ⟨D,hD,hn,fun Z hz _ => he Z hz⟩

variable (ha : A.M.StableOverAlgebraics) (hs : V.ArithmeticSpecials)
include ha hs

theorem arithmetic_optima (hy : Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X)) :
    optima V.data.e (arithmeticInside Y) = optima V.data.e (inside (Y : Set A.X)) := by
  have h (Z : Subvariety A.X) : V.data.e (ha.envelope Z) ≤ V.data.e Z := by
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,hs.domain_envelope]
    exact sub_le_sub_left ((sdim_strictMono A.smooth.1).monotone (ha.le_envelope Z)) _
  ext Z
  constructor
  · rintro ⟨⟨hz,_⟩,hm⟩
    exact ⟨hz,fun W hw hl =>
      (hm _ ⟨ha.envelope_le hy hw,ha.envelope_defined W⟩ (hl.trans_le (ha.le_envelope W))).trans_le (h W)⟩
  rintro ⟨hz,hm⟩
  have he : Z = ha.envelope Z := by
    by_contra hn
    exact (hm _ (ha.envelope_le hy hz) (lt_of_le_of_ne (ha.le_envelope Z) hn)).not_ge (h Z)
  exact ⟨⟨hz,he.symm ▸ ha.envelope_defined Z⟩,fun W hw => hm W hw.1⟩

theorem of_envelope (hb : ArithmeticBound V (ha.envelope Y) d) : Bound V d Y := by
  obtain ⟨D,hD,hd,hsub⟩ := hb
  obtain ⟨σ,hσ⟩ := ha.exists_outside hD hd
  obtain ⟨E,hE,he,hg⟩ := ModelObj.generic_dimension_gain ha Y
  let F := ha.act σ ⁻¹' D
  have hf : IsClosed F := hD.preimage (ha.act σ).continuous
  have hn : ¬ (Y : Set A.X) ⊆ F := fun h => hσ (image_subset_iff.mpr h)
  refine ⟨E ∪ F,hE.union hf,?_ ,fun Z hZ hl ht x hx => ?_⟩
  · obtain ⟨x,hx,hu,hv⟩ := Y.isIrreducible.2 _ _ hE.isOpen_compl hf.isOpen_compl
      (not_subset.mp he.not_ge) (not_subset.mp hn)
    exact fun h => (h hx).elim hu hv
  by_cases h' : (Z : Set A.X) ⊆ E
  · exact Or.inl (h' hx)
  have hgain := hg Z hZ h'
  have hzy := ha.envelope_le (ha.envelope_defined Y) (hZ.trans (ha.le_envelope Y))
  have hu : V.data.e (ha.envelope Z) < V.data.e (ha.envelope Y) := by
    simp only [Variation.source_defect_sdim,hs.domain_envelope ha] at ht ⊢
    omega
  exact Or.inr (hsub _ hzy (ha.envelope_defined _) (by omega) hu (ha.mapsTo_envelope Z σ (ha.le_envelope _ hx)))

theorem inputs_iff_arithmetic : ShortPower.Inputs d V ↔ ∀ Y : Subvariety A.X,
    Chow.DefinedOverAlgebraics A.M.chow (Y : Set A.X) → ArithmeticBound V Y d := by
  rw [inputs_iff_bounds]
  exact ⟨fun h Y _ => (h Y).arithmetic,fun h Y => of_envelope ha hs (h _ (ha.envelope_defined Y))⟩

end
end ZilberPink.Coordinates.CodimensionTest
