import ZilberPink.CompactFullRank
import ZilberPink.FullDomainSingular

/-!
# Zilber–Pink at full period dimension on a compact base

The numerical class is empty. The combined class covers
exactly the preimage of the singular locus of the chosen
quotient. Its maximal members are finite in number. There
is no torsion-freeness or arithmetic estimate hypothesis.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {z : X} {Γ : Subgroup (RationalChange r)}
    (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) (hc : M.ClassicallyCompact)
include hs hl hc

theorem domainConclusion_compact_full (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have hd : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ := by
    rw [V.full_domainPeriodImage_compact hs hΓ hl hc hp, closure_univ]
  apply V.fullConclusion_of_special_singular hs hΓ hl hd hp
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  let hΓ' := P.lattice.monodromyGroup_le hs hΓ
  rw [P.preimage_eq hΓ, ← P.lattice.data_eq hs]
  exact W.special_singular_of_dense hs hΓ' (P.domainLevel hl) (P.dense_image hΓ hd)
    P.isometry P.integral (W.isClosed_periodStabilizerCount hΓ' P.isometry P.integral hs hc)

theorem domainSingular_isClosed_compact_full (hp : V.data.p (whole X) = V.data.a (whole X)) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
  obtain ⟨_, he, h⟩ := V.domainConclusion_compact_full hs hΓ hl hc hp
  rw [← he]
  exact h.2.1.2.2

end ZilberPink.Coordinates.Variation
