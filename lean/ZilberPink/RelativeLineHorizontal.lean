import ZilberPink.RelativeLineOrbit
import ZilberPink.RelativeLineNormalization
import ZilberPink.HorizontalCoverMoving
import ZilberPink.JointDominanceCurves
import ZilberPink.MultisectionSolvable
import ZilberPink.ACLCurve

/-!
# Realization and finite character orbits from a normalized line

On the covering curve the normalized line gives an actual
stable Hodge target and a spread with horizontal lifts.
The surjection from the curve transfers finite character
orbits to every prescribed faithful spread of the original
model. If the projection of the curve also extends across
the model, the normalized line is a Hodge target for the
model itself.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel
noncomputable section

namespace AffineLine.ArithmeticChart

variable {P : Finset ℂ} (L : ArithmeticChart P) {A : ModelObj} (G : A.M.CurveProjection P)

theorem target_lifts : L.target.HasHodgeLifts :=
  L.target.hasHodgeLifts_of_curve (le_of_eq (sdim_whole L.deleted))

theorem cover : IsCoveringMap (L.regular.comp G.regular).onPoints :=
  G.cover.homeomorph_comp L.points

include L G in
theorem exists_horizontal (z : A.X) :
    ∃ (D : FaithfulSpread A z) (R : D.DeckRetraction), ∀ (r : ℕ) (V : Variation A.M r),
      D.FiniteTraceOrbit V ∧ ∀ E : V.MonodromySplit A.smooth z,
        ∃ K : D.MovingLift E, K.H = R.H ∧ K.marking.e = 1 ∧ K.HasFlags := by
  refine A.exists_cover_horizontal_spread L.target (L.regular.comp G.regular) L.stable (L.cover G) z ?_
  apply (G.finite (G.regular.onPoints (A.M.point z))).subset
  intro y hy
  exact L.points.injective hy

theorem finite_kernel {r : ℕ} (V : Variation A.M r) (z : A.X) :
    V.FiniteKernelImage (L.regular.comp G.regular) z :=
  V.finiteKernelImage_of_injective z _ (PathCover.loops_injective_cover (L.cover G) (A.M.point z))

include G in
theorem realization {r : ℕ} (V : Variation A.M r) (z : A.X) :
    ∃ W : V.MovingLoopRealization A.smooth, W.C = A ∧ W.B = L.target :=
  RegularInCharts.HasHodgeLifts.exists_realization (L.target_lifts (L.regular.comp G.regular)) L.stable (L.finite_kernel G V z)

end AffineLine.ArithmeticChart

namespace ProjectiveModel.SurjectiveCurve

variable {A : ModelObj} (R : A.M.SurjectiveCurve) (L : AffineLine.ArithmeticChart R.P)
  {r : ℕ} (V : Variation A.M r) (x : R.C.X) (D : FaithfulSpread A (R.f x))

include L in
theorem finiteTraceOrbit_of_arithmeticChart : D.FiniteTraceOrbit V := by
  obtain ⟨E,_,he⟩ := L.exists_horizontal R.proj x
  exact (FaithfulSpread.finiteTraceOrbit_iff_pull R.regular E D V (R.loops_at x)).mp
    (he _ (V.pullback R.regular)).1

theorem finiteOptima_one_of_arithmeticChart (hp : V.data.p (whole A.X) = 1)
    (ha : ∀ W : WeightedVariation L.target.M 0, L.target.ArithmeticJointFinite W) : V.FiniteOptima := by
  have hn : (V.pullback R.regular).data.p (whole R.C.X) ≠ 0 := by
    rw [V.pullback_period R.regular A.smooth,V.period_surjectiveCurve_full A.smooth R hp.le,hp]
    exact one_ne_zero
  let g := L.regular.comp R.proj.regular
  exact V.finiteOptima_one_of_hodgeLifts R.regular hp hn g (L.target_lifts g) L.stable
    (L.finite_kernel R.proj _ (R.C.M.value R.w)) ha

theorem realization_of_extended_projection {f : A.X → AffineLine.Space R.P}
    (hf : A.M.RegularInCharts (AffineLine.model R.P) f) (he : f ∘ R.f = R.proj.f) :
    ∃ W : V.MovingLoopRealization A.smooth, W.C = A ∧ W.B = L.target := by
  let g := L.regular.comp hf
  let y := R.C.M.value R.w
  have hc : IsCoveringMap (g.onPoints.comp R.regular.onPoints) := by
    have hh : g.onPoints.comp R.regular.onPoints = (L.regular.comp R.proj.regular).onPoints :=
      ContinuousMap.ext fun u => congrArg (L.target.M.point ∘ L.f) (congrFun he (R.C.M.value u))
    rw [hh]
    exact L.cover R.proj
  have hi : Injective (g.loops (R.f y)) := by
    intro a b hab
    obtain ⟨u,rfl⟩ := R.loops_at y a
    obtain ⟨v,rfl⟩ := R.loops_at y b
    refine congrArg (R.regular.loops y) (PathCover.loops_injective_cover hc (R.C.M.point y) ?_)
    rw [PathCover.loops_comp]
    exact hab
  exact RegularInCharts.HasHodgeLifts.exists_realization (L.target_lifts g) L.stable (V.finiteKernelImage_of_injective _ g hi)

end ProjectiveModel.SurjectiveCurve
end
end ZilberPink.Coordinates
