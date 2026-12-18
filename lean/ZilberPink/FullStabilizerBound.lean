import ZilberPink.AnalyticDomainClosure
import ZilberPink.FullDomainSingular
import ZilberPink.StabilizerComponents

/-!
# A sufficient algebraicity input at full rank

In an integral presentation only a single weight-zero tensor
variation is needed for the stabilizer strata. Together with
analyticity of the period-image closure, this suffices on bases
that need not be compact.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {z : X} {Γ : Subgroup (RationalChange r)}
    (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)
include hs hl

theorem domainConclusion_full_of_components
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hp : V.data.p (whole X) = V.data.a (whole X))
    (ha : DomainQuotient.AnalyticSubset (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))))
    (hc : (V.tensorVariation 2 1).HasBoundedComponents) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have hd := V.full_domainPeriodImage_closure_of_analytic hs hΓ hl ha hp
  exact V.fullConclusion_of_special_singular hs hΓ hl hd hp (V.special_singular_of_dense hs hΓ hl hd hQ hI
    (V.isClosed_periodStabilizerCount_of_components hΓ hQ hI hs hc))

end ZilberPink.Coordinates.Variation
