import ZilberPink.BKUAnchorRank
import ZilberPink.ProjectiveDensity
import ZilberPink.SmoothImage

/-!
# Fields of definition of special subvarieties containing a given point

In a smooth stable model, a special subvariety is defined over the
algebraic numbers if and only if it contains a point over that
field. Equivalently, it contains a point whose orbit rank agrees
with the rank of its own arithmetic envelope. The same rank
equality on a subvariety characterizes descent of every special
subvariety containing it.

Compare Saito and Schnell, [Fields of definition of Hodge loci,
Theorem 1](https://arxiv.org/pdf/1408.2488#page=1). The statements
here concern path specialness on the base and the field of
algebraic numbers. This file makes no claim about Hodge loci in
the Hodge bundle or more general fields of definition.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

open Set

theorem singleton_iff_algebraicPoint {X : Type} [TopologicalSpace X] [T1Space X]
    {n : ℕ} {M : ProjectiveModel X n} (hb : M.StableOverAlgebraics) (x : X) :
    Chow.DefinedOverAlgebraics M.chow {x} ↔ M.AlgebraicPoint x := by
  constructor
  · intro h
    have hk : x ∈ closure {t ∈ ({x} : Set X) | M.AlgebraicPoint t} := by
      rw [hb.closure_algebraicPoints h]
      exact mem_singleton x
    obtain ⟨t, ht, ha⟩ := (mem_closure_iff_frequently.mp hk).exists
    exact (mem_singleton_iff.mp ht) ▸ ha
  intro h
  apply (hb.definedOverAlgebraics_iff_invariant isClosed_singleton).mpr
  intro σ
  rw [image_singleton, hb.act_of_algebraicPoint σ h]

end ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

namespace ZilberPink.Coordinates.Variation

open Set

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {Y Z : Subvariety B.X}

theorem pathSpecial_defined_iff_envelope (hY : Y ∈ V.pathSpecial) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) ↔ V.data.a (hb.envelope Y) = V.data.a Y := by
  constructor
  · intro h
    rw [(hb.envelope_eq_iff Y).mpr h]
  intro h
  rw [V.pathSpecial_eq_smooth B.smooth] at hY
  apply (hb.envelope_eq_iff Y).mp
  exact ((hb.le_envelope Y).eq_or_lt.resolve_right fun ht =>
    (V.domain_lt_of_special_smooth B.smooth hY ht).ne h.symm).symm

theorem pathSpecial_defined_iff_point (hY : Y ∈ V.pathSpecial) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) ↔ ∃ x ∈ (Y : Set B.X),
      V.pointOrbitRank x = V.data.a (hb.envelope (ZilberPink.point x)) :=
  (V.pathSpecial_defined_iff_envelope hb hY).trans (V.domain_envelope_iff_point hb)

include hb in
theorem pathSpecial_defined_iff_arithmetic_point (hY : Y ∈ V.pathSpecial) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) ↔
      ∃ x ∈ (Y : Set B.X), Chow.DefinedOverAlgebraics B.M.chow {x} := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := Y.isIrreducible.1
    have hd := hb.closure_algebraicPoints h
    obtain ⟨t,ht,ha⟩ := (mem_closure_iff_frequently.mp (hd.symm ▸ hx)).exists
    exact ⟨t, ht, (hb.singleton_iff_algebraicPoint t).mpr ha⟩
  rintro ⟨x,hx,ha⟩
  exact (V.pathSpecial_defined_iff_envelope hb hY).mpr (V.domain_envelope_of_algebraic_point hb hx ha)

include hb in
theorem pathSpecial_defined_iff_algebraicPoint (hY : Y ∈ V.pathSpecial) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) ↔
      ∃ x ∈ (Y : Set B.X), B.M.AlgebraicPoint x := by
  simpa only [hb.singleton_iff_algebraicPoint] using V.pathSpecial_defined_iff_arithmetic_point hb hY

theorem pathSpecial_defined_of_le (hY : Y ∈ V.pathSpecial) (hle : Z ≤ Y)
    (hZ : V.data.a (hb.envelope Z) = V.data.a Z) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  (V.pathSpecial_defined_iff_envelope hb hY).mpr (V.domain_envelope_of_le hb hle hZ)

include hb in
theorem pathSpecial_defined_of_arithmetic_subvariety (hY : Y ∈ V.pathSpecial) (hle : Z ≤ Y)
    (hZ : Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) :=
  V.pathSpecial_defined_of_le hb hY hle (by rw [(hb.envelope_eq_iff Z).mpr hZ])

/-- A containing special subvariety with the same generic group
dimension exists. The criterion needs no uniqueness assertion. -/
theorem domain_envelope_iff_exists_defined_special :
    V.data.a (hb.envelope Z) = V.data.a Z ↔
      ∃ Y ∈ V.pathSpecial, Z ≤ Y ∧ V.data.g Y = V.data.g Z ∧
        Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  constructor
  · intro h
    obtain ⟨Y,hY,hle,hg⟩ := Data.exists_special (V.data_bounds B.smooth) Z
    rw [← V.pathSpecial_eq_smooth B.smooth] at hY
    exact ⟨Y,hY,hle,hg,V.pathSpecial_defined_of_le hb hY hle h⟩
  rintro ⟨Y,_,hle,hg,hY⟩
  exact le_antisymm ((V.domain_mono (hb.envelope_le hY hle)).trans_eq
    (V.domain_eq_smooth B.smooth hle hg.symm).symm) (V.domain_mono (hb.le_envelope Z))

theorem domain_envelope_iff_all_specials_defined :
    V.data.a (hb.envelope Z) = V.data.a Z ↔
      ∀ Y ∈ V.pathSpecial, Z ≤ Y → Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  refine ⟨fun h _ hY hle => V.pathSpecial_defined_of_le hb hY hle h, fun h => ?_⟩
  obtain ⟨Y,hY,hle,hg⟩ := Data.exists_special (V.data_bounds B.smooth) Z
  rw [← V.pathSpecial_eq_smooth B.smooth] at hY
  exact (V.domain_envelope_iff_exists_defined_special hb).mpr ⟨Y,hY,hle,hg,h Y hY hle⟩

end ZilberPink.Coordinates.Variation
