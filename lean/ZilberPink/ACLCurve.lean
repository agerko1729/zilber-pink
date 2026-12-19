import ZilberPink.AAGSurjectiveCurve
import ZilberPink.AAGCurveBasepoint
import ZilberPink.MTPullbackRanks
import ZilberPink.NFFinite

/-!
# Period rank on a curve carrying all the monodromy

The period rank of the curve is zero exactly if the
period rank of the whole base is zero.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (A : M.SurjectiveCurve)

include hs

theorem period_surjectiveCurve_zero_iff :
    V.data.p (A.regular.imageClosure (whole A.C.X)) = 0 ↔ V.data.p (whole X) = 0 := by
  let x := A.C.M.value A.w
  rw [← V.pullback_period A.regular hs,
    (V.pullback A.regular).period_zero_iff_finite_monodromy_smooth A.C.smooth x,
    V.period_zero_iff_finite_monodromy_smooth hs (A.f x),V.pullback_monodromyGroup_of_surjective A.regular x A.loops]

theorem period_surjectiveCurve_full (hp : V.data.p (whole X) ≤ 1) :
    V.data.p (A.regular.imageClosure (whole A.C.X)) = V.data.p (whole X) := by
  let Y := A.regular.imageClosure (whole A.C.X)
  have hn : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  have hm := V.period_mono (le_whole Y)
  have he : V.data.p Y = 0 ↔ V.data.p (whole X) = 0 := V.period_surjectiveCurve_zero_iff hs A
  change V.data.p Y = V.data.p (whole X)
  omega

end ZilberPink.Coordinates.Variation
