import ZilberPink.PeriodReachConclusion
import ZilberPink.ExactPresentations

/-!
# Which geometric premise is used below full period rank
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

theorem SingularPreimages.geometry (h : SingularPreimages) : HigherImageGeometry := by
  intro X _ _ n M hm r V _ hp _ _ _ z Γ hΓ hl _ _
  apply (V.domainGeometry_iff_residualImage hm hΓ hl.domain).mp
  by_cases he : V.data.p (whole X) = V.data.a (whole X)
  · exact V.domainGeometry_full hm hΓ hl.domain he
  exact (V.domainGeometry_iff_singular hm hΓ hl.domain).mpr (h ⟨X,n,M,hm⟩ r V hp he z Γ hΓ hl)

theorem arithmeticFiniteness_of_jets_and_singular (ha : CurveAndHigherJetTests) (hs : SingularPreimages) :
    ArithmeticFiniteness :=
  arithmeticFiniteness_of_jets_and_image_geometry ha hs.geometry

theorem atypicalLocus_of_jets_and_singular (ha : CurveAndHigherJetTests) (hs : SingularPreimages) :
    AtypicalLocusConjecture :=
  (arithmeticFiniteness_of_jets_and_singular ha hs).atypicalLocus
end
end ZilberPink.Coordinates
