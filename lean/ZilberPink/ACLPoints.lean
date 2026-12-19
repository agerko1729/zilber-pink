import ZilberPink.ACLCurve
import ZilberPink.CurveOptima
import ZilberPink.SaturatedPeriod
import ZilberPink.ABZExceptional

/-!
# Numerical exceptions on a curve carrying all periods

When period dimension is one the point test is a drop
of at least two in generic domain dimension.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth)

def exceptionalPoints : Set X := {x | V.pointOrbitRank x + 2 ≤ V.data.a (whole X)}

include hs

theorem exceptionalPoints_iff_optima_curve (hd : sdim (whole X) ≤ 1) :
    V.exceptionalPoints.Finite ↔ (optima V.data.e univ).Finite :=
  (V.conclusion_curve_iff hd (hs.2.analyticCover M.classicallyConnected) isClosed_univ).symm.trans
    (V.conclusion_curve_iff_finite_optima hs hd isClosed_univ)

variable (A : M.SurjectiveCurve) (hp : V.data.p (whole X) ≤ 1)

include hp

theorem exceptionalPoints_surjectiveCurve :
    (V.pullback A.regular).exceptionalPoints = A.f ⁻¹' V.exceptionalPoints := by
  have hg := V.group_eq_of_full_period hs (V.period_surjectiveCurve_full hs A hp)
  have hd := V.domain_eq_smooth hs (le_whole _) hg
  ext x
  change (V.pullback A.regular).pointOrbitRank x + 2 ≤ (V.pullback A.regular).data.a (whole A.C.X) ↔ _
  rw [V.pullback_pointOrbitRank,(V.pullback_ranks A.regular hs _).2,hd]
  rfl

theorem finite_exceptional_preimage_iff :
    (A.f ⁻¹' V.exceptionalPoints).Finite ↔ (optima (V.pullback A.regular).data.e univ).Finite := by
  rw [← V.exceptionalPoints_surjectiveCurve hs A hp]
  apply exceptionalPoints_iff_optima_curve _ A.C.smooth
  simp only [sdim,← A.proj.smooth.eq_height,Nat.cast_one,le_refl]

theorem finite_exceptional_preimage (h : V.FiniteOptima) : (A.f ⁻¹' V.exceptionalPoints).Finite := by
  apply (V.finite_exceptional_preimage_iff hs A hp).mpr
  have hi := h.regular_pullback A.regular hs Set.univ isClosed_univ
  have he : inside (univ : Set A.C.X) = univ := eq_univ_of_forall fun _ => subset_univ _
  rwa [he] at hi

end ZilberPink.Coordinates.Variation
