import ZilberPink.FlatFlag
import ZilberPink.AffineLine
import ZilberPink.Curve

/-!
# Finiteness at zero period rank and on punctured affine lines

At period rank zero the connected analytic cover of the base
suffices. In rank two on a smooth curve, this complements the
positive-period calculation. The analytic cover is constructed
explicitly on the complex affine line minus any finite set.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r)

theorem conclusion_period_zero (hs : M.Smooth) (hc : AnalyticCover M Set.univ)
    (hp : V.data.p (whole X) = 0) (A : Set X) : LocusConclusion V.data A :=
  locusConclusion_of_constant_group hs.1 (fun Z =>
    V.group_eq_of_period_zero (Y := whole X) hc hp (le_whole Z)) A

/-- The condition concerns the analytic cover of the base alone. -/
theorem conclusion_rank_two_covered_curve (W : Variation M 2) (hs : M.Smooth)
    (hd : sdim (whole X) ≤ 1) (hc : AnalyticCover M Set.univ) (A : Set X)
    (hA : IsClosed A) : LocusConclusion W.data A := by
  have hp : 0 ≤ W.data.p (whole X) := Int.natCast_nonneg _
  rcases eq_or_lt_of_le hp with he | he
  · exact conclusion_period_zero W hs hc he.symm A
  · exact conclusion_rank_two_curve W hs hd he A hA

/-- All rank-two variations, with arbitrary monodromy, on the complex
affine line with finitely many punctures. -/
theorem AffineLine.conclusion_rank_two (F : Finset ℂ) (W : Variation (AffineLine.model F) 2)
    (A : Set (AffineLine.Space F)) (hA : IsClosed A) : LocusConclusion W.data A :=
  conclusion_rank_two_covered_curve W (AffineLine.smooth F) (AffineLine.sdim_whole F).le
    (AffineLine.analyticCover F (whole _)) A hA

end ZilberPink.Coordinates
