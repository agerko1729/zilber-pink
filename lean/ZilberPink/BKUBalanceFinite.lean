import ZilberPink.BKUBalanceBounds
import ZilberPink.BKUBalanceFiber

/-!
# Bounding denominators using optima of a represented system

Finite optima for the represented system suffice wherever the
relative orbit loss is less than the excess plus either the
period-dimension bound or the arithmetic extension bound.
-/

namespace ZilberPink.Coordinates.PairProjector

open Set WeightedVariation IrreducibleFactors
noncomputable section
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics)
    (L : List (WeightedVariation B.M w)) {s : ℕ} {U : Variation B.M s}
    (h : (sum L).V.LocalHodgeRepresentation U) (Y : Subvariety B.X)

include h in
theorem bound_of_represented_period_drop
    (hf : (optima U.data.e (inside (Y : Set B.X))).Finite) :
    Bound (B := B) L Y {x ∈ (Y : Set B.X) | U.pointOrbitRank x + U.data.p Y < U.data.a Y} := by
  let G := {Z ∈ optima U.data.e (inside (Y : Set B.X)) | U.data.e Z < U.data.e Y}
  have hG : G.Finite := hf.subset (fun _ hz => hz.1)
  have hm := sdim_strictMono B.smooth.1
  have ht : Bound (B := B) L Y (⋃ Z ∈ G, (Z : Set B.X)) := by
    apply Bound.biUnion hG
    rintro Z ⟨hz, hd⟩
    have hl : Z ≤ Y := hz.1
    have hd' := hm.monotone hl
    have he := h.increment B.smooth hl
    simp only [Variation.source_defect_sdim] at hd
    exact of_orbit_drop (B := B) (L := L) hl (by omega)
  apply ht.subset
  rintro x ⟨hx, ha⟩
  obtain ⟨T, hxT, hT, he, hp⟩ := U.exists_same_orbit_extension (B := B)
    (show point x ≤ Y from singleton_subset_iff.mpr hx)
  have hd : U.data.e T < U.data.e Y := by
    have hn : 0 ≤ U.data.p T := Int.natCast_nonneg _
    rw [Variation.source_defect_sdim, Variation.source_defect_sdim, he, U.domain_point]
    omega
  obtain ⟨Z, hz, hl, hd'⟩ := exists_optimal_above sdim U.data.e (inside (Y : Set B.X)) (sdim Y)
    (fun _ hu => hm.monotone hu) (fun _ _ _ _ hv => hm hv) (x := T) hT
  exact mem_iUnion₂.mpr ⟨Z, ⟨hz, hd'.trans_lt hd⟩, hl (hxT rfl)⟩

include h in
theorem bound_of_represented_envelope
    (hf : (optima U.data.e (CMSweep.arithmeticInside B (hb.envelope Y))).Finite) :
    Bound (B := B) L Y
      {x ∈ (Y : Set B.X) | ∃ Z ≤ hb.envelope Y, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) ∧
        U.data.e Z < U.data.e (hb.envelope Y) ∧ x ∈ (Z : Set B.X)} := by
  let G := {Z ∈ optima U.data.e (CMSweep.arithmeticInside B (hb.envelope Y)) |
    U.data.e Z < U.data.e (hb.envelope Y)}
  have hG : G.Finite := hf.subset (fun _ hz => hz.1)
  have ht : Bound (B := B) L Y (⋃ Z ∈ G, (Y : Set B.X) ∩ (Z : Set B.X)) := by
    apply Bound.biUnion hG
    rintro Z ⟨hz, hd⟩
    have hl : Z ≤ hb.envelope Y := hz.1.1
    have hd' := (sdim_strictMono B.smooth.1).monotone hl
    have he := h.increment B.smooth hl
    simp only [Variation.source_defect_sdim] at hd
    exact bound_inter_arithmetic hb L Y hz.1.2 (by omega)
  apply ht.subset
  rintro x ⟨hx, T, ht, ha, hd, hxT⟩
  obtain ⟨Z, hz, hle, hlt⟩ := U.exists_arithmetic_optimum (A := (hb.envelope Y : Set B.X)) (Z := T) ⟨ht, ha⟩
  exact mem_iUnion₂.mpr ⟨Z, ⟨hz, hlt.trans_lt hd⟩, hx, hle hxT⟩

include h in
/-- One denominator bound works at every point detected by
either the period inequality on Y or an arithmetic extension. -/
theorem bound_of_relative_loss (hu : U.ArithmeticSpecials (B := B)) (hf : U.FiniteOptima) :
    Bound (B := B) L Y {x ∈ (Y : Set B.X) |
      (sum L).V.relativeOrbitRank (B := B) U Y - (sum L).V.relativeOrbitRank (B := B) U (point x) <
        ((sum L).V.data.a Y - (sum L).V.pointOrbitRank x - sdim (hb.envelope Y)) +
          max (sdim (hb.envelope Y) - U.data.p Y) (U.orbitExtensionBound hb (point x) Y)} := by
  have hf' : (optima U.data.e (B.M.arithmeticInside (hb.envelope Y : Set B.X))).Finite := by
    rw [U.arithmetic_optima_eq hb (hb.envelope_defined Y)]
    exact (hf _ (hb.envelope Y).isClosed).subset (fun _ hz => hz.1)
  apply ((bound_of_represented_period_drop L h Y (hf _ Y.isClosed)).union
    (bound_of_represented_envelope hb L h Y hf')).subset
  rintro x ⟨hx, hl⟩
  unfold Variation.relativeOrbitRank at hl
  rw [Variation.domain_point, Variation.domain_point] at hl
  by_cases he : U.pointOrbitRank x + U.data.p Y < U.data.a Y
  · exact Or.inl ⟨hx, he⟩
  obtain ⟨T, ht, hy, ha, hr, hd⟩ :=
    hu.exists_arithmetic_orbit_extension hb (show point x ≤ Y from singleton_subset_iff.mpr hx)
  refine Or.inr ⟨hx, T, hy, ha, ?_, ht (hb.le_envelope _ (mem_singleton x))⟩
  simp only [Variation.source_defect_sdim, hr, hu.domain_envelope hb, U.domain_point]
  omega

include h in
/-- With at most one additional orbit dimension this leaves
only arithmetic points of excess exactly one on an arithmetic
input with maximal represented period rank. The missing orbit
dimension must disappear completely at the point. -/
theorem bound_of_represented_one (hu : U.ArithmeticSpecials (B := B)) (hf : U.FiniteOptima)
    (hr : (sum L).V.relativeOrbitRank (B := B) U Y ≤ 1) :
    Bound (B := B) L Y {x ∈ PointExcess.drops False (sum L).V Y (cutoff hb Y) |
      ¬ (Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) ∧ Chow.DefinedOverAlgebraics B.M.chow {x} ∧
        U.data.p Y = sdim Y ∧ (sum L).V.data.a Y = (sum L).V.pointOrbitRank x + sdim Y + 1 ∧
        (sum L).V.relativeOrbitRank (B := B) U Y = 1 ∧ (sum L).V.relativeOrbitRank (B := B) U (point x) = 0)} := by
  apply (bound_of_relative_loss hb L h Y hu hf).subset
  rintro x ⟨hx, he⟩
  have hp := h.relativeOrbitRank_nonneg (B := B) (point x)
  have hd := hx.2.2
  unfold cutoff at hd
  rw [Variation.source_defect_sdim] at hd
  refine ⟨hx.1, ?_⟩
  unfold Variation.orbitExtensionBound
  have hper := U.period_le_sdim Y
  have hdim := (sdim_strictMono B.smooth.1).monotone (hb.le_envelope Y)
  by_contra! hlt
  apply he
  have hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
    by_contra hn
    have hl : Y < hb.envelope Y := lt_of_le_of_ne (hb.le_envelope Y) fun eq => hn ((hb.envelope_eq_iff _).mp eq.symm)
    have ht := sdim_strictMono B.smooth.1 hl
    omega
  have ha : Chow.DefinedOverAlgebraics B.M.chow {x} := by
    by_contra hn
    have ht := Variation.dimension_pos_of_not_defined hb hn
    omega
  exact ⟨hY, ha, by omega, by omega, by omega, by omega⟩

end
end ZilberPink.Coordinates.PairProjector
