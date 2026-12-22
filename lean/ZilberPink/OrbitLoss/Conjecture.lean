import ZilberPink.OrbitLoss.Estimates
import ZilberPink.OrbitLoss.Fibers

/-!
# Testing low adjoint level by embedded period maps

Scalar Legendre parameters give a closed period embedding after
passing to a cover of a dense open and shrinking again. Their
adjoint indices have absolute value at most one. Thus adding them
preserves the upper bound two for the joint generic Lie algebra.
-/

namespace ZilberPink.Coordinates.BKU

open OrbitLoss WeightedVariation DomainQuotient
noncomputable section

/-- The proper-map conjecture restricted to systems whose entire
generic Lie algebra has adjoint indices between -2 and 2. -/
def LowConjecture : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), Γ ≤ D.atlas.integralIdentityGroup B.smooth z →
    Γ.relIndex (D.atlas.integralGenericGroup B.smooth z) ≠ 0 → NeatLevel Γ →
    IsProperMap (D.atlas.hodgePeriodMap hg B.smooth) → LevelAtMostTwo (B := B) D.atlas →
    (maximalMembers (atypical D.atlas hg)).Finite

private theorem marker_level {B : ModelObj} (P : Legendre.Parameter B.M) :
    LevelAtMostOne (B := B) P.weighted.V := by
  intro _ _ _ i j hij
  change 1 < |UpperCharts.label i - UpperCharts.label j| at hij
  fin_cases i <;> fin_cases j <;> norm_num [UpperCharts.label] at hij

private theorem family_level {B : ModelObj} (F : ScalarChart B) (v : ScalarChart.Index B → ℂ)
    [IrreducibleSpace (F.source v)] (W : WeightedVariation B.M 1)
    (hl : LevelAtMostTwo (B := B) W.V) : LevelAtMostTwo (B := F.base v) (sum (F.family v W)).V := by
  refine level_sum _ fun U hu => ?_
  rcases List.mem_append.mp hu with hm | hp
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact fun x X hx j k hjk => marker_level (B := F.base v) (F.parameter v i) x X hx j k (by omega)
  rw [List.mem_singleton.mp hp]
  exact LevelAtMost.pullback (F.regular v) hl

/-- The tested weight-one variation may have negative Hodge indices
and its period map need not be proper or at a neat level. -/
theorem LowConjecture.openPointBound (h : LowConjecture) (B : ModelObj)
    (W : WeightedVariation B.M 1) (hl : LevelAtMostTwo (B := B) W.V) : W.V.OpenPointBound := by
  obtain ⟨P, C, f, hf, _, _, _, hd, he, hm⟩ := W.V.exists_finite_open_connectedLevel 4
  let g := P.regular.comp hf
  let U := WeightedVariation.pullback g W
  apply (W.V.openPointBound_iff_pullback_of_dimension g hd he).mpr
  obtain ⟨x, _, hx⟩ := (U.V.group_isGreatest (whole C.X)).1
  obtain ⟨F, hF⟩ := ScalarChart.exists_patch x
  obtain ⟨v, hv, ha, hg⟩ := Legendre.NeatMarker.exists_offsets U x (fun i : ScalarChart.Index C => F.scalar x i.1)
  have hx' : x ∈ F.source v := ⟨hF, ha⟩
  letI := C.irreducible_openPart (F.open_source v) ⟨x, hx'⟩
  let z : (F.base v).X := ⟨x, hx'⟩
  obtain ⟨hk, G, hG⟩ := F.embedded v U hv z hg hx (hm x)
  have hh := family_level F v U (LevelAtMost.pullback g hl)
  have hb := embedded_pointBound (F.base v) (sum (F.family v U)) z hk G hG
    (fun Γ hΓ hi hj hn hp => h _ _ _ z Γ hΓ hi hj hn hp (level_toStalk hh))
  apply (U.V.openPointBound_iff_pullback_of_dimension (F.regular v) (F.dense v) (F.dimension v)).mpr
  exact AffinePrincipal.Markers.openPointBound_of_sum (F.mem_family v U) hb

end
end ZilberPink.Coordinates.BKU

/-!
## Separating the general conjecture by adjoint Hodge level

The low-level assertion is the proper-map conjecture when every
generic adjoint degree has absolute value at most two. The
higher-level assertion is closedness of the entire strict Hodge
locus when each nonzero rationally simple ideal of connected
monodromy has level at least three. It has no properness premise.
-/

namespace ZilberPink.Coordinates.BKU

open OrbitLoss Set WeightedVariation
noncomputable section

/-- Zariski closedness of the union of all proper special
subvarieties. There is no bound on the fixed part. -/
def HighAlgebraicity : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r) (z : B.X),
    MonodromyLevelAboveTwo (B := B) V z → IsClosed (ZilberPink.locus (properSpecial (B := B) V))

theorem Conjecture.high (h : Conjecture) : HighAlgebraicity := by
  intro B r V z hn
  have ha := conjecture_iff_analytic.mp h
  have hz := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp ha)
  have ho := (zilberPink_iff_numerical_nondensity.mp hz).finiteOptima B V
  rw [←strictDrops_eq_locus]
  exact (closed_of_level V hn (ho _ (whole B.X).isClosed)).1

private theorem first_nondense (h : HighAlgebraicity) {B : ModelObj} {z : B.X}
    {H : Finset (WeightedVariation B.M 0)}
    (hn : MonodromyLevelAboveTwo (B := B) (sum H.toList).V z) : ¬ Dense (firstDrops (B := B) H) := by
  let V := (sum H.toList).V
  have hc := h B _ V z hn
  rw [←strictDrops_eq_locus] at hc
  have hs : firstDrops (B := B) H ⊆ strictDrops (B := B) V := by
    intro x hx
    have ht := hx.1
    rw [PairLoss.score, PairLoss.loss, Variation.domain_point] at ht
    exact sub_pos.mp ht
  obtain ⟨x, _, he⟩ := (V.domain_isGreatest (whole B.X)).1
  exact fun hD => he.not_lt (closure_minimal hs hc (hD x))

private theorem minimal_nondense {B : ModelObj} {d : ℕ} {H : Finset (WeightedVariation B.M 0)}
    (hb : (sum H.toList).V.OpenPointBound) : ¬ Dense (PairProjector.minimalDrops (B := B) d H) := by
  obtain ⟨O, ho, ⟨x, hx⟩, ht⟩ := hb
  intro h
  obtain ⟨y, hy, he⟩ := mem_closure_iff.mp (h x) O ho hx
  have hl := he.1.1.2.2
  rw [Variation.source_defect_sdim] at hl
  have := ht y hy
  omega

/-- This is an equivalence of universal assertions. Neither assertion
on the right has been proved in general. The left side imposes no
simplicity, full monodromy or bound on adjoint Hodge level. -/
theorem conjecture_iff_levels : Conjecture ↔ LowConjecture ∧ HighAlgebraicity := by
  constructor
  · exact fun h => ⟨fun B r D z Γ hg hi hf hn hp _ => h B r D z Γ hg hi hf hn hp, h.high⟩
  rintro ⟨hl, hh⟩
  apply OrbitLoss.conjecture_iff_nondensity.mpr
  intro B d z H _ _ hf _
  constructor
  · intro h
    apply first_nondense hh (z := z)
    apply monodromy_above_sum
    intro U hu
    have hi := Finset.mem_toList.mp hu
    have hn := hf U hi
    exact ⟨hn.full, hn.simple, h.2.2.2 U hi⟩
  intro h
  let T := sum H.toList
  have hT : LevelAtMostTwo (B := B) T.V :=
    level_sum _ fun U hu => h.2.2 U (Finset.mem_toList.mp hu)
  let W := T.V.weightOneLift T.weight
  have he := T.V.weightOneLift_orbit T.weight
  have ha : LevelAtMostTwo (B := B) W.V := (level_iff_of_orbit_eq
    (B := B) (T.V.weightOneLift_representation T.weight) (he _) (k := 2) (by norm_num)).mpr hT
  exact minimal_nondense ((hl.openPointBound B W ha).orbit he)

end
end ZilberPink.Coordinates.BKU
