import ZilberPink.SheafZilberPink
import ZilberPink.StalkVariationRanks

/-!
# Zilber–Pink with a filtration on the complexified integral stalks
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- At each arithmetic level, the combined atypical locus is a
union of finitely many of its atypical special subvarieties.
The output uses the indicated splitting to write the intrinsic
filtration in period coordinates. Every D admits such a splitting. -/
def StalkZilberPinkConjecture : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (H : B.X → B.X → Mat r) (h : D.Splits H),
    let V := (D.charts h).variation
    ∀ (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
      V.ArithmeticLevel B.smooth z Γ → FiniteUnion (V.atypicalByDimension hΓ)

/-- Only one splitting, base point and domain level per variation. -/
def StalkOneLevel : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r),
    ∃ (H : B.X → B.X → Mat r) (h : D.Splits H),
      let V := (D.charts h).variation
      ∃ (z : B.X) (Γ : Subgroup (RationalChange r)) (hΓ : V.monodromyGroup z ≤ Γ),
        V.DomainLevel B.smooth z Γ ∧ FiniteUnion (V.atypicalByDimension hΓ)

theorem stalkZilberPink_iff : StalkZilberPinkConjecture ↔ ZilberPinkConjecture := by
  rw [← sheafZilberPink_iff]
  exact ⟨fun h B r D => h B r D.toStalk D.H D.splits_toStalk,fun h B r D _ hs => h B r (D.charts hs)⟩

theorem StalkZilberPinkConjecture.oneLevel (h : StalkZilberPinkConjecture) : StalkOneLevel := by
  intro B r D
  obtain ⟨H,hs⟩ := D.exists_splitting
  obtain ⟨z⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨Γ,hΓ,hl⟩ := (D.charts hs).variation.exists_arithmeticLevel B.smooth z
  exact ⟨H,hs,z,Γ,hΓ,hl.domain,h B r D H hs z Γ hΓ hl⟩
end
end ZilberPink.Coordinates
