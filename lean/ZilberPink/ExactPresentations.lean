import ZilberPink.ExactConclusion
import ZilberPink.ExactNumerical

/-!
# An earlier criterion using crossing presentations and singular preimages

`ZilberPinkReduction.lean` proves `SingularPreimages` and derives
`AtypicalLocusConjecture` from `CurveAndHigherJetTests` alone.
The later reduction does not require crossing presentations.
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- A compactification and resolution statement expressed as regular surjections.
    No construction of these presentations for arbitrary models is assumed silently. -/
def CrossingPresentations : Prop := ∀ B : ModelObj, B.M.HasExactCrossingCover

/-- The place where algebraicity of the singular preimage is still used.
    The target measures the entire period image at the given level. -/
def SingularPreimages : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), 2 ≤ V.data.p (whole B.X) →
    V.data.p (whole B.X) ≠ V.data.a (whole B.X) →
    ∀ (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
      V.ArithmeticLevel B.smooth z Γ → IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)

theorem geometry_of_crossings_and_singular (hc : CrossingPresentations) (hs : SingularPreimages) :
    HigherImageGeometry := by
  intro X _ _ n M hm r V _ hp _ _ _ z Γ hΓ hl _ _
  let B : ModelObj := ⟨X,n,M,hm⟩
  exact ⟨fun h => (h (hc B)).elim,fun _ he => hs B r V hp he z Γ hΓ hl⟩

theorem atypicalLocus_of_jets_crossings_and_singular
    (ha : CurveAndHigherJetTests) (hc : CrossingPresentations) (hs : SingularPreimages) :
    AtypicalLocusConjecture :=
  atypicalLocus_of_jets_and_image_geometry ha (geometry_of_crossings_and_singular hc hs)
end
end ZilberPink.Coordinates
