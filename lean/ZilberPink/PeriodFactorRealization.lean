import ZilberPink.PeriodFactorOptima
import ZilberPink.ABZAdjoint
import ZilberPink.ArithmeticLine

/-!
# Arithmetic comparisons on a nonconstant pullback

To use a comparison for the moving adjoint it suffices to
find it for a pullback with nonzero period dimension. If
the full pulled-back system is locally represented by a
comparison system pulled back from a curve, only the whole
input on that curve needs an estimate.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r s : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M r)

theorem finiteOptima_of_whole_curve (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (h : (optima V.data.e (inside univ)).Finite) : V.FiniteOptima := by
  letI := M.t1
  letI := M.noetherian
  intro A hA
  by_cases he : A = univ
  · rwa [he]
  exact (finite_inside_curve hs.1 hd hA he).subset fun _ hZ => hZ.1

variable (hs : M.Smooth) (hp : V.data.p (whole X) = 1) {f : T → X} (hf : N.RegularInCharts M f)
    (hn : (V.pullback hf).data.p (whole T) ≠ 0) (ht : N.Smooth)

include hs hp hn ht

theorem finiteOptima_of_nonconstant_loops (R : (V.pullback hf).MovingLoopRealization ht)
    (h : R.B.OrdinaryPowerFinite R.W) : V.FiniteOptima :=
  (V.finiteOptima_iff_nonconstant_one hs hp hf hn ht).mpr
    (R.finiteOptima ((R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr h))

theorem finiteOptima_of_nonconstant_moving {u : T} (D : (V.pullback hf).MonodromySplit ht u)
    (R : D.moving.weighted.RepresentedOnCover) (h : R.B.OrdinaryPowerFinite R.W) : V.FiniteOptima :=
  (V.finiteOptima_iff_nonconstant_one hs hp hf hn ht).mpr
    (D.finite_of_representation R ((R.B.arithmeticJointFinite_iff_powers R.W R.stable).mpr h))

variable {B : ModelObj} (W : Variation B.M s) (hd : sdim (whole B.X) ≤ 1)
    {g : T → B.X} (hg : N.RegularInCharts B.M g)
    (hr : (W.pullback hg).LocalHodgeRepresentation (V.pullback hf))

include hd hr

theorem finiteOptima_of_curve_representation (h : (optima W.data.e (inside univ)).Finite) : V.FiniteOptima :=
  (V.finiteOptima_iff_nonconstant_one hs hp hf hn ht).mpr
    (hr.finiteOptima ht ((W.finiteOptima_of_whole_curve B.smooth hd h).regular_pullback hg B.smooth))

theorem finiteOptima_of_curve_measurements (hB : B.M.StableOverAlgebraics)
    (hm : W.MeasurementEstimates) (hb : ¬ B.M.ClassicallyCompact → B.SectorComparison W univ) :
    V.FiniteOptima := by
  apply V.finiteOptima_of_curve_representation hs hp hf hn ht W hd hg hr
  have hi := (hm.jetEstimates B.smooth hB).interior B.smooth hB
  have he : B.BoundaryComparison W univ := by
    by_cases hc : B.M.ClassicallyCompact
    · haveI := B.M.compactSpace_points_iff.mpr hc
      exact B.boundaryComparison_of_compact W univ isCompact_univ
    exact (hb hc).boundary
  exact (he.finite_descent hB B.M.definedOverAlgebraics_univ (hi.displaced B.smooth hB univ) hi.height).1

end ZilberPink.Coordinates.Variation
