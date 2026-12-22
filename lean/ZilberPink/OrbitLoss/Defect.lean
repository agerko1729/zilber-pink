import ZilberPink.BKUAnchorArithmeticBound
import ZilberPink.BKUBalanceFiber
import ZilberPink.FrozenPowerPeriod

/-!
# Period defect under local Hodge representations

Let V locally represent U. To compare their period defects on Y,
choose a point where the generic fiber bound for V holds. Freezing
the fiber of U there produces a subvariety T through that point with
p_U(T) = 0 and dim T ≥ dim Y − p_U(Y). Then

  p_V(Y) − p_U(Y) ≤ p_V(T) ≤ a_V(T) − a_U(T) ≤ a_V(Y) − a_U(Y).

If the defects agree, the source optima for V and period optima for
U coincide away from excess fiber dimension. In period dimension at
most two the exceptional optima form a finite set. In any dimension,
finite period optima for U give a uniform pair projector bound on the
union of all Z ⊆ Y with δ_V(Z) < δ_U(Y).
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {r s : ℕ}

namespace Variation

/-- Inside any input every point is on a subvariety contracted by the period
map whose dimension is at least the generic fiber dimension. -/
theorem exists_large_contracted (U : Variation B.M s) {Y : Subvariety B.X} {x : B.X}
    (hx : x ∈ (Y : Set B.X)) :
    ∃ T ≤ Y, x ∈ (T : Set B.X) ∧ U.data.p T = 0 ∧ sdim Y - U.data.p Y ≤ sdim T := by
  let W := U.frozenPair x
  let C := (U.asWeighted.freeze x).V
  obtain ⟨T, ht, hy, ha, hf⟩ := W.exists_same_orbit_extension (B := B)
    (show point x ≤ Y from singleton_subset_iff.mpr hx)
  have he : W.data.p = U.data.p := ShortPower.period_frozenPair (A := B) U.asWeighted x
  have hc : C.data.p T = 0 := ShortPower.period_freeze (A := B) U.asWeighted x T
  have hr : W.LocalHodgeRepresentation C := (C.directSum_quotient_left U rfl).representation
  have hl := hr.period_add_orbit_le_of_zero B.smooth hc
  have hm := C.domain_mono ht
  have hj : C.data.a (point x) = W.data.a (point x) := by
    rw [C.domain_point, W.domain_point]
    exact (U.pullback_pointOrbitRank (B.M.regular_const B.M x) x).trans (U.frozenPair_point x).symm
  rw [he, ha] at hl
  rw [hj] at hm
  rw [he] at hf
  have hn : 0 ≤ U.data.p T := Int.natCast_nonneg _
  exact ⟨T, hy, ht rfl, by omega, by omega⟩

/-- The generic upper bound on fiber dimension works on singular
inputs too, by passing to a smooth dense open. -/
theorem exists_relative_open_fiber_bound (V : Variation B.M r) (Y : Subvariety B.X) :
    ∃ G : Set B.X, IsOpen G ∧ ((Y : Set B.X) ∩ G).Nonempty ∧
      ∀ T ≤ Y, ((T : Set B.X) ∩ G).Nonempty → sdim T - V.data.p T ≤ sdim Y - V.data.p Y := by
  let P := AnchorSpread.piece B Y
  obtain ⟨G, hg, ⟨u, hu⟩, hb⟩ := (V.pullback P.regular).exists_open_fiber_bound P.B.smooth
  obtain ⟨E, ho, he⟩ := P.embedding.isInducing.isOpen_iff.mp hg
  have hy := P.range_val.subset (mem_range_self u)
  refine ⟨P.U ∩ E, P.isOpen.inter ho, ⟨P.val u, hy.2, hy.1, he.symm.subset hu⟩, ?_⟩
  rintro Z hz ⟨x, hx, hp, hxe⟩
  obtain ⟨t, rfl⟩ := P.range_val.symm.subset ⟨hp, hz hx⟩
  obtain ⟨T, ht, hT⟩ := RationalSweep.exists_lift P hz ⟨_, hx, mem_range_self _⟩
  have hd := hb T ⟨t, ht.symm.subset hx, he.subset hxe⟩
  rwa [V.pullback_period P.regular B.smooth, V.pullback_period P.regular B.smooth,
    P.dimension_of_whole, ← P.regular.sdim_imageClosure_eq_of_injOn T P.embedding.injective.injOn,
    hT, P.image_of_whole] at hd

namespace LocalHodgeRepresentation

variable {V : Variation B.M r} {U : Variation B.M s} (h : V.LocalHodgeRepresentation U)
include h

/-- The decrease in period dimension is bounded by the decrease in
orbit dimension, on each irreducible closed subvariety separately. -/
theorem period_defect_le (Y : Subvariety B.X) : U.data.δ Y ≤ V.data.δ Y := by
  obtain ⟨_, _, ⟨x, hx, hx'⟩, hv⟩ := V.exists_relative_open_fiber_bound (B := B) Y
  obtain ⟨T, ht, hxT, hp, hd⟩ := U.exists_large_contracted (B := B) hx
  have h₁ := hv T ht ⟨x, hxT, hx'⟩
  have h₂ := h.period_add_orbit_le_of_zero B.smooth hp
  have h₃ := h.increment B.smooth ht
  unfold Data.δ
  omega

/-- When the defects agree on Y, each source optimum with no excess
fiber dimension for V is a period optimum for U and conversely. -/
theorem optimum_iff_of_defect_eq {Y Z : Subvariety B.X}
    (he : U.data.δ Y = V.data.δ Y) (hd : sdim Z - V.data.p Z ≤ sdim Y - V.data.p Y) :
    Z ∈ optima V.data.e (inside (Y : Set B.X)) ↔ Z ∈ optima U.data.δ (inside (Y : Set B.X)) := by
  have hb (T : Subvariety B.X) (ht : T ∈ optima U.data.δ (inside (Y : Set B.X))) :
      V.data.e T ≤ U.data.δ T - (sdim Y - V.data.p Y) := by
    have hf := CodimensionTest.relative_fiber (A := B) U (show T ≤ Y from ht.1)
      (CodimensionTest.orbit_growth_period ht (show Y ∈ inside (Y : Set B.X) from Subset.rfl))
    have ha := h.increment B.smooth (show T ≤ Y from ht.1)
    unfold Data.δ at he ⊢
    rw [source_defect_sdim]
    omega
  constructor
  · intro hz
    have hm := sdim_strictMono B.smooth.1
    obtain ⟨T, ht, hle, hu⟩ := exists_optimal_above sdim U.data.δ (inside (Y : Set B.X)) (sdim Y)
      (fun _ hy => hm.monotone hy) (fun _ _ _ _ hh => hm hh) hz.1
    rcases hle.eq_or_lt with rfl | hlt
    · exact ht
    have hi := hz.2 T ht.1 hlt
    have hr := hb T ht
    have hh := h.period_defect_le (B := B) Z
    rw [source_defect_sdim] at hi
    change U.data.δ Z ≤ V.data.a Z - V.data.p Z at hh
    omega
  intro hz
  have hr := hb Z hz
  rw [source_defect_sdim] at hr
  have hh : V.data.δ Z ≤ U.data.δ Z := by
    change V.data.a Z - V.data.p Z ≤ U.data.δ Z
    omega
  apply CodimensionTest.period_optima_subset (A := B) V _
  exact ⟨hz.1, fun T ht hzt => (hh.trans_lt (hz.2 T ht hzt)).trans_le (h.period_defect_le (B := B) T)⟩

/-- In period dimension at most two any subvariety with excess fiber
dimension is a divisor in the complement of a fixed dense open. This
gives finiteness on Y, including its singular points. -/
theorem finite_optima_of_defect_eq {Y : Subvariety B.X}
    (he : U.data.δ Y = V.data.δ Y) (hp : V.data.p Y ≤ 2)
    (hf : (optima U.data.δ (inside (Y : Set B.X))).Finite) :
    (optima V.data.e (inside (Y : Set B.X))).Finite := by
  letI := B.M.noetherian
  obtain ⟨G, ho, ⟨x, hx, hu⟩, hb⟩ := V.exists_relative_open_fiber_bound (B := B) Y
  refine (hf.union (finite_maximalMembers_inside (Y.isClosed.inter ho.isClosed_compl))).subset ?_
  intro Z hz
  by_cases hd : sdim Z - V.data.p Z ≤ sdim Y - V.data.p Y
  · exact Or.inl ((h.optimum_iff_of_defect_eq (B := B) he hd).mp hz)
  right
  refine ⟨fun t ht => ⟨hz.1 ht, fun ht' => hd (hb Z hz.1 ⟨t, ht, ht'⟩)⟩, fun W hw hlt => ?_⟩
  have hw' : W < Y := lt_of_le_of_ne (show W ≤ Y from Subset.trans hw inter_subset_left)
    (fun hh => (hw (hh.symm ▸ hx)).2 hu)
  have h₁ := sdim_strictMono B.smooth.1 hlt
  have h₂ := sdim_strictMono B.smooth.1 hw'
  have hn : 0 ≤ V.data.p Z := Int.natCast_nonneg _
  omega

end LocalHodgeRepresentation
end Variation

namespace PairProjector

variable {w : ℤ} (L : List (WeightedVariation B.M w)) {U : Variation B.M s}
    (h : (sum L).V.LocalHodgeRepresentation U) (Y : Subvariety B.X)

include h in
/-- One denominator bound covers all represented defect drops at once.
The irreducible subvarieties in the union need not be special. -/
theorem bound_of_represented_period_locus
    (hf : (optima U.data.δ (inside (Y : Set B.X))).Finite) :
    Bound (B := B) L Y (locus {Z | Z ≤ Y ∧ U.data.δ Z < U.data.δ Y}) := by
  let H := {Z : Subvariety B.X | Z ≤ Y ∧ U.data.δ Z < U.data.δ Y}
  have hm : maximalMembers H ⊆ optima U.data.δ (inside (Y : Set B.X)) := by
    rintro Z ⟨⟨hz, hd⟩, hm⟩
    exact ⟨hz, fun T ht hlt => lt_of_not_ge fun hh => hm T ⟨ht, hh.trans_lt hd⟩ hlt⟩
  obtain ⟨hs, he, _⟩ := finiteLocus_of_finite_max B.smooth.1 H (hf.subset hm)
  change Bound (B := B) L Y (locus H)
  rw [he]
  apply Bound.biUnion hs
  rintro Z ⟨⟨hz, hd⟩, _⟩
  have hi := h.increment B.smooth hz
  have hp := U.period_mono hz
  unfold Data.δ at hd
  exact of_orbit_drop (B := B) (L := L) hz (by omega)

include h in
/-- When the two period defects agree on Y, this covers every strict
drop of period defect for the original list, including drops along
subvarieties of positive period dimension. -/
theorem bound_of_period_defect
    (hf : (optima U.data.δ (inside (Y : Set B.X))).Finite) :
    Bound (B := B) L Y (locus {Z | Z ≤ Y ∧ (sum L).V.data.δ Z < U.data.δ Y}) := by
  apply (bound_of_represented_period_locus L h Y hf).subset
  intro x hx
  obtain ⟨Z, ⟨hz, hd⟩, hxZ⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨Z, ⟨hz, (h.period_defect_le (B := B) Z).trans_lt hd⟩, hxZ⟩

variable {L Y}

/-- Passing to points gives every loss strictly greater than a(Y) − k. -/
theorem Bound.excess_of_defect {k m : ℤ} {arith : Prop}
    (hb : Bound (B := B) L Y (locus {Z | Z ≤ Y ∧ (sum L).V.data.δ Z < k}))
    (hm : (sum L).V.data.e Y - m < k) :
    Bound (B := B) L Y (PointExcess.drops arith (sum L).V Y m) := by
  apply hb.subset
  rintro x ⟨hx, _, hp⟩
  refine mem_iUnion₂.mpr ⟨point x, ⟨singleton_subset_iff.mpr hx, ?_⟩, rfl⟩
  rw [Data.δ, Variation.domain_point, Variation.period_point]
  omega

end PairProjector

end
end ZilberPink.Coordinates
