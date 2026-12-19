import ZilberPink.RestrictedLevelPrincipal
import ZilberPink.RestrictedLevelNeat

/-!
# Restricting the arithmetic levels in the universal conjecture

Domain-preserving extensions outside the generic group are optional.
It suffices to test neat integral arithmetic levels inside the
generic group, even when the original monodromy admits no such level.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

def GenericLevelZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel B.smooth z Γ),
      (∀ e ∈ Γ, e.l ∈ D.atlas.genericGroup z) →
      FiniteUnion (D.atlas.atypicalBySheaf B.smooth hg hl.domain)

def NeatIntegralZilberPink : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel B.smooth z Γ),
      Γ ≤ D.atlas.integralDomainGroup B.smooth z → NeatLevel Γ →
      FiniteUnion (D.atlas.atypicalBySheaf B.smooth hg hl.domain)

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n}

theorem Variation.neatLevel_principal (V : Variation M r) (hs : M.Smooth) (z : X) {l : ℕ}
    (hl : l = 3 ∨ l = 4) : NeatLevel (V.principalDomainGroup hs z l) :=
  neatLevel_of_principal hl fun e he => ((V.mem_principalDomainGroup hs z l e).mp he).2

theorem AnalyticZilberPink.genericLevel (h : AnalyticZilberPink) : GenericLevelZilberPink :=
  fun B r D z Γ hg hl _ => h B r D z Γ hg hl

theorem GenericLevelZilberPink.neatIntegral (h : GenericLevelZilberPink) : NeatIntegralZilberPink :=
  fun B r D z Γ hg hl hi _ => h B r D z Γ hg hl (fun _ he => (hi he).1.2)

theorem NeatIntegralZilberPink.principal (h : NeatIntegralZilberPink) {l : ℕ} [NeZero l]
    (hl : l = 3 ∨ l = 4) : PrincipalWeightOneZilberPink l := by
  intro B r D _ z hg
  exact h B r D z _ hg (D.atlas.arithmeticLevel_principal B.smooth z l)
    (D.atlas.principalDomainGroup_le B.smooth z l) (D.atlas.neatLevel_principal B.smooth z hl)

theorem analyticZilberPink_iff_neatIntegral : AnalyticZilberPink ↔ NeatIntegralZilberPink :=
  ⟨fun h => h.genericLevel.neatIntegral,fun h =>
    (analyticZilberPink_iff_principalWeightOne (l := 3) (.inl rfl)).mpr (h.principal (.inl rfl))⟩

theorem analyticZilberPink_iff_genericLevel : AnalyticZilberPink ↔ GenericLevelZilberPink :=
  ⟨AnalyticZilberPink.genericLevel,fun h => analyticZilberPink_iff_neatIntegral.mpr h.neatIntegral⟩

end
end ZilberPink.Coordinates
