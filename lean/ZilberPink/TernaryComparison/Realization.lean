import ZilberPink.FamilyComparison.ArithmeticMatches
import ZilberPink.PermutedSpinSystem
import ZilberPink.QuadraticSlicePoles
import ZilberPink.QuadraticSliceMonodromy
import ZilberPink.SpinProductMoving
import ZilberPink.TernaryRigidity.Orbits
import ZilberPink.TernaryDescent.Tests
import ZilberPink.ArithmeticMatchBound
import ZilberPink.FamilyComparison.ClosedFiber

/-!
# Generic moving loop realization for rational ternary ideals

On a principal open every point is reached by a loop-surjective
quadratic slice. The ordinary trace theorem there yields a moving
loop realization, hence full arithmetic matches at all points of
the principal open. The direct image of the moving adjoint
on a dense open preserves the rational ternary condition.
-/

namespace ZilberPink.Coordinates

open Function Set WeightedVariation Fuchsian Fuchsian.SpinSquare SpinProduct
noncomputable section

namespace AffinePrincipal

open PathCover.QuadraticSlice

theorem arithmeticFullMatches_ternary {d : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0) :
    let A := obj p hp
    ∀ V : WeightedVariation A.M 0, FullTernary (A := A) V.V →
      V.arithmeticFullMatches (A := A) = univ := by
  intro A V ⟨z, D, ht, hv⟩
  apply eq_univ_of_forall
  intro y
  cases d with
  | zero =>
    have hl := V.V.period_le_sdim (whole A.X)
    rw [show sdim (whole A.X) = 0 from dimension p hp] at hl
    have hm := V.V.monodromyDimension_zero_of_period_zero (A := A) z
      (le_antisymm hl (Int.natCast_nonneg _))
    have ha : V.V.data.a (whole A.X) = 0 := by
      rw [← hv.orbitFromMonodromy.at_point z]
      apply Filtered.rank_eq_zero_of_le
      rw [show lieSpace (V.V.rational_algebraicMonodromy z) = ⊥ from Submodule.finrank_eq_zero.mp hm]
      exact bot_le
    exact V.arithmetic_match_of_zero (le_antisymm
      (((V.V.domain_isGreatest _).2 ⟨y, mem_univ y, rfl⟩).trans_eq ha) (Filtered.rank_nonneg _ _))
  | succ d =>
    let x := back p y
    obtain ⟨q, u, N, _, _, _, hl⟩ := exists_slices hp
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x.val‖
    let n := max N m
    let c := (n : ℂ) • u
    let b := endTerm q c x
    let P := poles q c b
    let B := ClosedFamily.plane P
    let f : B.X → A.X := mapPlane q c b
    have hf : B.M.RegularInCharts A.M f := regular q c b
    have hh (t : B.X) : Surjective (FundamentalGroup.map hf.onPoints (B.M.point t)) :=
      hl x n (le_max_left _ _) (hm.le.trans (Nat.cast_le.mpr (le_max_right _ _))) _
    let t := AffineLine.of 1 (one_valid q c x)
    have he : f t = y := (mapPlane_one q c x).trans (into_back p y)
    let W := pullback hf V
    have hW := hv.pullback_of_loops (A := B) (B := A) hf hh t
    let a := ScottMotion.defaultMark P
    have ha := ScottMotion.defaultMark_algebraic P
    obtain ⟨E⟩ := W.V.exists_monodromySplit_smooth B.smooth (ClosedFamily.mark a)
    have hE := ht.pullback_of_loops (B := B) hf hh E
    have ho := (EllipticMotion.omits_iff_moving E).mp (Permuted.omits_ternary E hE a)
    obtain ⟨R⟩ := TubeModel.realization_of_motion ha E (ho.aligns ha)
    have hY := W.arithmeticFullMatches_of_loopRealization (A := B) hW R
    rw [← he]
    exact hY.ge (mem_univ t)

end AffinePrincipal

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}

theorem WeightedVariation.nonmeagre_matches_of_full_ternary (U : WeightedVariation A.M 0)
    (h : FullTernary (A := A) U.V) : ¬ IsMeagre (A.M.value ⁻¹' U.arithmeticFullMatches) := by
  obtain ⟨x, D, hD, hU⟩ := h
  obtain ⟨d, ⟨F⟩⟩ := A.M.exists_coverProjection
  let C := F.sourceModel
  let B := F.targetModel
  let S := pullback F.sourcePiece.regular U
  let u := Classical.arbitrary C.X
  have hd : DenseRange F.sourcePiece.val := dense_iff_closure_eq.mpr F.sourcePiece.closure_range
  have hS := (U.V.pullback_fullMonodromyLie_iff_of_dense F.sourcePiece.regular hd u).mpr (hU.at_point _)
  obtain ⟨E⟩ := S.V.exists_monodromySplit_smooth C.smooth u
  obtain ⟨_, W, G, hG, hq⟩ := F.ternary_quotient hD E
  let T := G.moving.weighted
  have hn : ¬ IsMeagre (B.M.value ⁻¹' T.arithmeticFullMatches) := by
    letI := B.M.locallyCompactSpace_points
    have ht := AffinePrincipal.arithmeticFullMatches_ternary F.p F.ne_zero T (full_moving (A := B) hG)
    rw [ht, preimage_univ]
    exact not_isMeagre_of_isOpen isOpen_univ ⟨B.M.point (F.project u), mem_univ _⟩
  apply U.nonmeagre_arithmeticFullMatches_transfer T F.sourcePiece.regular F.project_regular
    hd F.project_surjective.denseRange _ hn
  intro t
  obtain ⟨φ, hφ⟩ := hq.representation.preferred t
  have hm := E.moving.weighted.orbitMatch_of_representation (A := C) (B := B)
    T hφ.self.2.2.1 hφ.self.2.2.2
  have ht : S.V.pointOrbitRank t = E.moving.variation.pointOrbitRank t := by
    letI := C.M.t1
    rw [← S.V.domain_point, ← E.moving.variation.domain_point]
    exact congrFun (hS.moving_orbit E).symm _
  exact (S.orbitMatch_iff_of_representation T (U := E.moving.weighted)
    (S.V.endSubsystem_representation C.smooth u E.moving) ht (F.project t)).mpr hm

theorem Variation.MonodromySplit.genericRealization_of_ternary (E : V.MonodromySplit A.smooth z)
    (h : Dimension.TernaryIdeals (A := A) E) : V.GenericMovingRealization (A := A) :=
  E.genericRealization_iff_nonmeagre.mpr
    (E.moving.weighted.nonmeagre_matches_of_full_ternary (full_moving (A := A) h))

theorem Variation.genericRealization_of_small (V : Variation A.M r) (z : A.X)
    (h : r ≤ 3 ∨ V.monodromyDimension z ≤ 5) : V.GenericMovingRealization (A := A) := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth A.smooth z
  exact E.genericRealization_of_ternary (Dimension.TernaryIdeals.of_small (A := A) E h)

/-- The rational point test alone suffices for all optima with
rational ternary ideals, including arbitrary complex inputs and
fixed factors. It applies to the arithmetic targets in all ranks. -/
theorem RationalPointTest.ternaryConjecture (h : RationalPointTest) : BKU.TernaryConjecture := by
  apply BKU.ternaryConjecture_iff_principal.mpr
  intro d p hp r W hw ht
  let U : WeightedVariation (AffinePrincipal.obj p hp).M 0 := ⟨r, W, hw⟩
  exact U.finiteOptima_of_arithmeticFullMatches h (AffinePrincipal.arithmeticFullMatches_ternary p hp U ht)

end
end ZilberPink.Coordinates

/-!
## Closed fiber and trace orbit for rational ternary ideals
-/

namespace ZilberPink.Coordinates
open Fuchsian.SpinSquare
noncomputable section
variable {A : ModelObj} {z x : A.X} {r : ℕ} {V : Variation A.M r}

theorem Variation.MonodromySplit.closedFiber_of_ternary (E : V.MonodromySplit A.smooth x)
    (h : Dimension.TernaryIdeals (A := A) E) : Nonempty (E.ClosedFiberRealization (A := A)) :=
  E.genericRealization_iff_closed_fiber.mp (E.genericRealization_of_ternary h)

theorem FaithfulSpread.finite_of_ternary (D : FaithfulSpread A z) (E : V.MonodromySplit A.smooth x)
    (h : Dimension.TernaryIdeals (A := A) E) : D.FiniteTraceOrbit V :=
  D.finite_of_generic_realization (E.genericRealization_of_ternary h)

theorem FaithfulSpread.finite_of_small_monodromy (D : FaithfulSpread A z) (V : Variation A.M r) (x : A.X)
    (h : r ≤ 3 ∨ V.monodromyDimension x ≤ 5) : D.FiniteTraceOrbit V :=
  D.finite_of_generic_realization (V.genericRealization_of_small x h)

end
end ZilberPink.Coordinates
