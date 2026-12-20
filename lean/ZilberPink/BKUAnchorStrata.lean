import ZilberPink.BKUAnchorGain
import ZilberPink.BKUAnchorSpecials
import ZilberPink.ArcResolutionDone
import ZilberPink.SmoothSpecial

/-!
# Orbit dimension on arithmetic envelopes

The orbit dimension of an envelope is the minimum orbit dimension
among the special subvarieties over the algebraic numbers containing
the original subvariety. Each lower bound on the increase in orbit
dimension defines a countable union of special subvarieties on the
base. No uniqueness or finiteness of the covering family is asserted.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Z Y : Subvariety B.X}

theorem domain_envelope_eq_of_eq (hle : Z ≤ Y) (he : V.data.a Z = V.data.a Y) :
    V.data.a (hb.envelope Z) = V.data.a (hb.envelope Y) := by
  have h := V.envelope_contraction hb hle
  have hm := V.domain_mono (hb.envelope_le (hb.envelope_defined Y) (hle.trans (hb.le_envelope Y)))
  omega

theorem envelopeGain_eq_of_domain_eq (hle : Z ≤ Y) (he : V.data.a Z = V.data.a Y) :
    V.envelopeGain hb Z = V.envelopeGain hb Y := by
  unfold envelopeGain
  rw [V.domain_envelope_eq_of_eq hb hle he, he]

/-- Some special enlargement preserves both the orbit dimension and its gain. -/
theorem exists_special_envelopeGain_eq (Z : Subvariety B.X) :
    ∃ Y ∈ V.pathSpecial, Z ≤ Y ∧ V.data.a Z = V.data.a Y ∧
      V.envelopeGain hb Z = V.envelopeGain hb Y := by
  obtain ⟨Y, hY, hle, hg⟩ := Data.exists_special (V.data_bounds B.smooth) Z
  rw [← V.pathSpecial_eq_smooth B.smooth] at hY
  have ha := V.domain_eq_smooth B.smooth hle hg.symm
  exact ⟨Y, hY, hle, ha, V.envelopeGain_eq_of_domain_eq hb hle ha⟩

/-- The minimum is attained by a special enlargement of the envelope. -/
theorem domain_envelope_minimum (Z : Subvariety B.X) :
    IsLeast (V.data.a '' {Y ∈ V.pathSpecial | Z ≤ Y ∧
      Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)}) (V.data.a (hb.envelope Z)) := by
  constructor
  · obtain ⟨Y, hY, hle, ha, _⟩ := V.exists_special_envelopeGain_eq hb (hb.envelope Z)
    exact ⟨Y, ⟨hY, (hb.le_envelope Z).trans hle,
      V.pathSpecial_defined_of_arithmetic_subvariety hb hY hle (hb.envelope_defined Z)⟩, ha.symm⟩
  rintro _ ⟨Y, ⟨_, hle, hd⟩, rfl⟩
  exact V.domain_mono (hb.envelope_le hd hle)

def envelopeGainLocus (k : ℤ) : Set B.X :=
  {x | k ≤ V.envelopeGain hb (ZilberPink.point x)}

def envelopeGainSpecials (k : ℤ) : Set (Subvariety B.X) :=
  {Y ∈ V.pathSpecial | k ≤ V.envelopeGain hb Y}

theorem subset_envelopeGainLocus_iff (k : ℤ) (Z : Subvariety B.X) :
    (Z : Set B.X) ⊆ V.envelopeGainLocus hb k ↔ k ≤ V.envelopeGain hb Z := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := (V.envelopeGain_minimum hb Z).1
    rw [← he]
    exact h hx
  exact fun h _ hx => h.trans (V.envelopeGain_le_point hb hx)

theorem countable_envelopeGainSpecials (k : ℤ) : (V.envelopeGainSpecials hb k).Countable := by
  have h := V.countable_special_smooth B.smooth (V.closedTransported B.smooth)
  rw [← V.pathSpecial_eq_smooth B.smooth] at h
  exact h.mono fun _ hY => hY.1

theorem envelopeGainLocus_eq_iUnion (k : ℤ) :
    V.envelopeGainLocus hb k = ⋃ Y ∈ V.envelopeGainSpecials hb k, (Y : Set B.X) := by
  ext x
  rw [mem_iUnion₂]
  constructor
  · intro hx
    obtain ⟨Y, hY, hle, _, he⟩ := V.exists_special_envelopeGain_eq hb (ZilberPink.point x)
    exact ⟨Y, ⟨hY, he ▸ hx⟩, hle (mem_singleton x)⟩
  rintro ⟨Y, hY, hx⟩
  exact (V.subset_envelopeGainLocus_iff hb k Y).mpr hY.2 hx

theorem not_algebraicPoint_of_mem_envelopeGainLocus {k : ℤ} (hk : 0 < k)
    {x : B.X} (hx : x ∈ V.envelopeGainLocus hb k) : ¬ B.M.AlgebraicPoint x := by
  intro ha
  have hd := (hb.singleton_iff_algebraicPoint x).mpr ha
  have h := hk.trans_le hx
  rw [envelopeGain, (hb.envelope_eq_iff (ZilberPink.point x)).mpr hd, sub_self] at h
  exact lt_irrefl _ h

theorem envelopeGainSpecials_no_algebraicPoint {k : ℤ} (hk : 0 < k)
    (hY : Y ∈ V.envelopeGainSpecials hb k) : ¬ ∃ x ∈ (Y : Set B.X), B.M.AlgebraicPoint x := by
  rintro ⟨x, hx, ha⟩
  exact V.not_algebraicPoint_of_mem_envelopeGainLocus hb hk
    ((V.subset_envelopeGainLocus_iff hb k Y).mpr hY.2 hx) ha

/-- Threshold one selects precisely the special subvarieties that fail to descend. -/
theorem envelopeGainSpecials_one :
    V.envelopeGainSpecials hb 1 = {Y ∈ V.pathSpecial |
      ¬ Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)} := by
  ext Y
  change (_ ∧ 1 ≤ V.envelopeGain hb Y) ↔ _
  by_cases hY : Y ∈ V.pathSpecial
  · have hn := V.envelopeGain_nonneg hb Y
    simp only [mem_setOf_eq, hY, true_and, V.pathSpecial_defined_iff_envelope hb hY]
    unfold envelopeGain at hn ⊢
    omega
  · simp only [mem_setOf_eq, hY, false_and]

/-- On each irreducible subvariety the gain at a point agrees with the
gain of the subvariety outside a countable union of proper closed sets. -/
theorem envelopeGain_very_general (Z : Subvariety B.X) :
    ∃ S : Set (Set B.X), S.Countable ∧ (∀ C ∈ S, IsClosed C ∧ C ⊂ (Z : Set B.X)) ∧
      {x ∈ (Z : Set B.X) | V.envelopeGain hb (ZilberPink.point x) ≠ V.envelopeGain hb Z} = ⋃₀ S := by
  let k := V.envelopeGain hb Z + 1
  let F := fun Y : Subvariety B.X => (Z : Set B.X) ∩ (Y : Set B.X)
  refine ⟨F '' V.envelopeGainSpecials hb k, (V.countable_envelopeGainSpecials hb k).image F, ?_, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    refine ⟨Z.isClosed.inter Y.isClosed, ssubset_of_subset_not_subset inter_subset_left ?_⟩
    intro h
    have hl : Z ≤ Y := h.trans inter_subset_right
    have hk := hY.2.trans (V.envelopeGain_antitone hb hl)
    exact (lt_add_one _).not_ge hk
  rw [sUnion_image]
  change _ = ⋃ Y ∈ V.envelopeGainSpecials hb k, (Z : Set B.X) ∩ (Y : Set B.X)
  rw [← inter_iUnion₂, ← V.envelopeGainLocus_eq_iUnion hb k]
  ext x
  change (_ ∧ _) ↔ (_ ∧ V.envelopeGain hb Z + 1 ≤ V.envelopeGain hb (ZilberPink.point x))
  by_cases hx : x ∈ (Z : Set B.X)
  · have hm := V.envelopeGain_le_point hb hx
    simp only [hx, true_and]
    omega
  · simp only [hx, false_and]

end ZilberPink.Coordinates.Variation
