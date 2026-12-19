import ZilberPink.MKAdjoint
import ZilberPink.ADHGeometry
import ZilberPink.SMDomain

/-!
# Small moving orbit at every rational domain level

The numerical class is empty. Finiteness and properness of
the combined locus allow torsion, extra identifications by
the level, and a noncompact base.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth}
    {z x : X} {Γ : Subgroup (RationalChange r)}

theorem MonodromySplit.small_every_level (D : V.MonodromySplit hs x)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (ha : D.moving.variation.data.a (whole X) ≤ 1) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  obtain ⟨hf,he,_⟩ := D.small hΓ ha
  exact ⟨hf,he,V.domainConclusion_of_finiteOptima hs hΓ
    (V.domainGeometry_one hs hΓ hl ((D.period_le_moving _).trans ha)) hf⟩

theorem small_monodromy_every_level (V : Variation M r) (hs : M.Smooth)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hd : V.monodromyDimension x ≤ 3) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  obtain ⟨D⟩ := V.exists_monodromySplit hs x (M.fixedPart hs)
  exact D.small_every_level hΓ hl (D.moving.variation.domain_le_one_low_rank (D.rank_eq.le.trans hd) _)

end ZilberPink.Coordinates.Variation
