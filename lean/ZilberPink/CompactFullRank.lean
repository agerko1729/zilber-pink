import ZilberPink.FullDomain
import ZilberPink.TorsionFreeDomain

/-!
# The compact full-rank case at torsion-free level

Full rank on a smooth compact base makes the period map
surjective onto the domain quotient. If the level is
torsion-free that quotient is regular everywhere.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}

theorem hodgeConclusion_compact_full_torsionFree (hΓ : V.monodromyGroup z ≤ Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hs : M.Smooth) (hc : M.ClassicallyCompact) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  apply V.hodgeConclusion_of_full_torsionFree hΓ hQ hI hN hs hfree hp
  rw [V.full_hodgePeriodImage_compact hΓ hQ hI hN hs hc hp, closure_univ]

theorem domainConclusion_compact_full_torsionFree (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hc : M.ClassicallyCompact) (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  apply V.domainConclusion_of_full_torsionFree hs hΓ hl hfree hp
  rw [V.full_domainPeriodImage_compact hs hΓ hl hc hp, closure_univ]

end ZilberPink.Coordinates.Variation
