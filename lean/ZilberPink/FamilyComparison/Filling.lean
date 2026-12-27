import ZilberPink.FamilyComparison.ArithmeticMatches
import ZilberPink.MovingPeriods.Comparison
import ZilberPink.StrataTubeConclusion
import ZilberPink.StrataTubeConjugate
import ZilberPink.AnalyticFiberField

/-!
# One comparison with a filling model

The filling model can be complex. A generic moving loop realization
there supplies a single full arithmetic target at every point of the
source, even where the original comparisons are critical. The
remaining optimal-finiteness hypothesis concerns only the external
square of that one target.
-/

namespace ZilberPink.Coordinates

open Set Function WeightedVariation ModelConjugation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {U : WeightedVariation A.M w} {W : WeightedVariation B.M w}
    {x : A.X} {y : B.X}

theorem WeightedVariation.OrbitMatch.full_target_of_generic_filling
    (h : U.OrbitMatch W x y) (hx : U.V.pointOrbitRank x = U.V.data.a (whole A.X))
    (hw : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X))
    (hr : W.V.GenericMovingRealization (A := B)) :
    ∃ (C : ModelObj) (T : WeightedVariation C.M 0) (u : C.X),
      C.M.StableOverAlgebraics ∧ T.V.FullMonodromyLie C.smooth u ∧
      ∀ (V : WeightedVariation A.M 0), U.V.LocalHodgeRepresentation V.V →
        ∀ t, ∃ v, V.OrbitMatch T t v := by
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth B.smooth y
  have hn := D.genericRealization_iff_nonmeagre.mp hr
  obtain ⟨C, T, u, hc, hT, hm⟩ := D.moving.weighted.nonmeagre_arithmeticFullMatches_iff.mp hn
  obtain ⟨O, ho, hne, hO⟩ := (D.moving.weighted.nonmeagre_matches_iff_open T).mp hm
  refine ⟨C, T, u, hc, hT, fun V hV t => ?_⟩
  obtain ⟨b, hb⟩ := (h.plots hx hw).points t
  obtain ⟨z, hz, hmatch, _⟩ := hb.equal_in_open hw ho hne
  obtain ⟨v, hv⟩ := hO hz
  obtain ⟨φ, hφ⟩ := hV.preferred t
  have he : W.V.pointOrbitRank z = D.moving.variation.pointOrbitRank z := by
    letI := B.M.t1
    rw [← W.V.domain_point, ← D.moving.variation.domain_point]
    exact congrFun (D.orbit_eq_of_filling hw).symm _
  have ht := orbitMatch_of_represented_match V D.moving.weighted hmatch hφ.self
    (W.V.endSubsystem_representation B.smooth _ D.moving) he
  exact ⟨v, ht.trans hv⟩

theorem Variation.MonodromySplit.finiteOptima_of_matched_square
    {r : ℕ} {V : Variation A.M r} {z : A.X} (E : V.MonodromySplit A.smooth z)
    (T : WeightedVariation B.M 0) (hm : ∀ a, ∃ b, E.moving.weighted.OrbitMatch T a b)
    (hf : (T.externalPair T).V.FiniteOptima) : V.FiniteOptima := by
  apply FrozenOne.moving_finiteOptima V.asWeighted E
  intro a
  obtain ⟨b, hb⟩ := hm a
  apply (FrozenOne.pair E.moving.weighted a).finiteOptima_of_matches (T.externalPair T) hf
  intro t
  obtain ⟨v, hv⟩ := hm t
  have h : (E.moving.weighted.freeze a).OrbitMatch T t b := hb
  exact ⟨⟨b, v⟩, h.plus hv⟩

theorem WeightedVariation.OrbitMatch.generic_filling_reduction
    (h : U.OrbitMatch W x y) (hx : U.V.pointOrbitRank x = U.V.data.a (whole A.X))
    (hw : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X))
    (hr : W.V.GenericMovingRealization (A := B)) :
    U.V.GenericMovingRealization (A := A) ∧
      ∃ (C : ModelObj) (T : WeightedVariation C.M 0) (u : C.X),
        C.M.StableOverAlgebraics ∧ T.V.FullMonodromyLie C.smooth u ∧
        ((T.externalPair T).V.FiniteOptima → U.V.FiniteOptima) := by
  obtain ⟨C, T, u, hc, hT, hm⟩ := h.full_target_of_generic_filling hx hw hr
  obtain ⟨E⟩ := U.V.exists_monodromySplit_smooth A.smooth x
  have hE := hm E.moving.weighted (U.V.endSubsystem_representation A.smooth _ E.moving)
  refine ⟨E.genericRealization_iff_nonmeagre.mpr ?_, C, T, u, hc, hT, E.finiteOptima_of_matched_square T hE⟩
  exact E.moving.weighted.nonmeagre_arithmeticFullMatches_iff.mpr
    ⟨C, T, u, hc, hT, E.moving.weighted.nonmeagre_matches_of_forall T hE⟩

/-- With a stable filling base, a single comparison suffices for
generic realization. No map between these bases is required. -/
theorem WeightedVariation.OrbitMatch.genericRealization_of_stable_filling
    (h : U.OrbitMatch W x y) (hx : U.V.pointOrbitRank x = U.V.data.a (whole A.X))
    (hw : W.V.data.a (whole B.X) ≤ W.V.data.p (whole B.X)) (hb : B.M.StableOverAlgebraics) :
    U.V.GenericMovingRealization (A := A) :=
  U.genericRealization_of_nonmeagre_matches W hb (U.nonmeagre_matches_of_forall W (h.plots hx hw).points)

theorem ModelConjugation.FillingComparison.full_target (h : FillingComparison (A := A) U)
    (hm : OneArithmeticMatch) :
    ∃ (C : ModelObj) (T : WeightedVariation C.M 0) (u : C.X),
      C.M.StableOverAlgebraics ∧ T.V.FullMonodromyLie C.smooth u ∧
      ∀ (V : WeightedVariation A.M 0), U.V.LocalHodgeRepresentation V.V →
        ∀ t, ∃ v, V.OrbitMatch T t v := by
  obtain ⟨B, W, x, y, hw, hx, hxy⟩ := h
  exact hxy.full_target_of_generic_filling hx hw (oneArithmeticMatch_iff_generic_realization.mp hm B _ W.V)

end
end ZilberPink.Coordinates

/-!
## Simultaneous realization for generic coefficient fields

A single exceptional set for the coefficient tuple suffices for
all dimensions and all systems. Only the principal open at one
end of a dominant correspondence has a coefficient restriction.
The assertion on conjugation changes equations alone.
-/

namespace ZilberPink.Coordinates

open Function Set AffinePrincipal TubeModel
noncomputable section

variable {A B C : ModelObj} {d k r : ℕ}

def ModelObj.AllGenericRealizations (B : ModelObj) : Prop :=
  ∀ (r : ℕ) (V : Variation B.M r), V.GenericMovingRealization (A := B)

theorem ModelObj.AllGenericRealizations.of_dominant_cover (h : B.AllGenericRealizations)
    {f : C.X → A.X} {g : C.X → B.X}
    (hf : C.M.RegularInCharts A.M f) (hg : C.M.RegularInCharts B.M g)
    (hd : DenseRange f) (he : DenseRange g) (hc : IsCoveringMap hg.onPoints)
    (hs : ∀ y, (g ⁻¹' {y}).Finite) : A.AllGenericRealizations := by
  intro _ V
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth (Classical.arbitrary A.X)
  let U := E.moving.weighted
  obtain ⟨W, y, hw, _, _, hm⟩ := U.exists_comparison_of_dominant_cover E.fullLie hf hg hd he hc hs
  apply E.genericRealization_iff_nonmeagre.mpr
  exact U.nonmeagre_arithmeticFullMatches_transfer W hf hg hd he hm
    ((W.genericRealization_iff_nonmeagre hw).mp (h _ W.V))

theorem ModelObj.AllGenericRealizations.primitive (h : A.AllGenericRealizations)
    {z : A.X} (D : FaithfulSpread A z) (V : Variation A.M r) : D.HasPrimitiveInclusion V :=
  (D.finite_iff_primitive V).mp (D.finite_of_generic_realization (h _ V))

namespace TubeModel

def RealizesPrincipal (p : PrimeChart.Pol d) : Prop :=
  ∀ (hp : p ≠ 0), (AffinePrincipal.obj p hp).AllGenericRealizations

theorem realizesPrincipal_of_generated {a : Vec k} (h : a ∉ exceptionalCoefficients k)
    {p : PrimeChart.Pol (d + 1)} (ha : ∀ i, p.coeff i ∈ generated a) : RealizesPrincipal p := by
  intro hp _ V
  let B := AffinePrincipal.obj p hp
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth B.smooth (Classical.arbitrary B.X)
  exact E.genericRealization_iff_nonmeagre.mpr (nonmeagre_matches hp ha E.moving.weighted E.fullLie h)

theorem exists_conjugate_realizing (p : PrimeChart.Pol (d + 1)) :
    ∃ σ : ArithmeticAut, RealizesPrincipal (MvPolynomial.map σ.toRingHom p) := by
  obtain ⟨σ, k, a, ha, he⟩ := exists_good_conjugate (insert 0 p.coeffs)
  refine ⟨σ, realizesPrincipal_of_generated ha (fun i => ?_)⟩
  rw [MvPolynomial.coeff_map]
  apply he
  by_cases hi : p.coeff i = 0
  · rw [hi]
    exact Finset.mem_insert_self ..
  exact Finset.mem_insert_of_mem
    (MvPolynomial.mem_coeffs_iff.mpr ⟨i, MvPolynomial.mem_support_iff.mpr hi, rfl⟩)

/-- Change the coefficient embedding in a deleted-point equation.
No comparison of individual variations across that change is required. -/
theorem oneArithmeticMatch_iff_line_invariance :
    OneArithmeticMatch ↔ ∀ (p : PrimeChart.Pol 1) (σ : ArithmeticAut),
      RealizesPrincipal (MvPolynomial.map σ.toRingHom p) → RealizesPrincipal p := by
  constructor
  · exact fun h _ _ _ _ => oneArithmeticMatch_iff_generic_realization.mp h _
  intro h p hp _ B V z hV _ _ _ _
  obtain ⟨σ, hσ⟩ := exists_conjugate_realizing (d := 0) p
  have hv := h p σ hσ hp _ V.V
  by_contra hn
  have ht := (V.genericRealization_iff_nonmeagre hV).mp hv
  rw [not_nonempty_iff_eq_empty.mp hn, preimage_empty] at ht
  exact ht IsMeagre.empty

end TubeModel
end
end ZilberPink.Coordinates
