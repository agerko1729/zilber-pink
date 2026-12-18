import ZilberPink.HodgeFiniteness
import ZilberPink.HodgeStabilizer
import ZilberPink.IntegralPresentation

/-!
# Finiteness at the given rational level

The two universal propositions are equivalent. Both remain open.
The proof uses a change of lattice in one direction and restriction
to the domain stabilizer in the other. Both preserve the classes
of flags in the domain.
-/

namespace ZilberPink.Coordinates

open Set

/-- Rational groups preserving the domain, containing monodromy
and virtually contained in the integral generic group. -/
def DomainFiniteness : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [IrreducibleSpace X] (n : ℕ)
    (M : ProjectiveModel X n) (hs : M.Smooth)
    (r : ℕ) (V : Variation M r) (z : X) (Γ : Subgroup (RationalChange r))
    (hΓ : V.monodromyGroup z ≤ Γ), V.DomainLevel hs z Γ →
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ)

theorem HodgeFiniteness.domain (h : HodgeFiniteness) : DomainFiniteness := by
  intro X _ _ n M hs r V z Γ hΓ hl
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  exact (P.conclusion_iff hΓ).mpr
    (h X n M hs r _ z _ _ P.isometry P.integral P.normalizes)

theorem DomainFiniteness.hodge (h : DomainFiniteness) : HodgeFiniteness := by
  intro X _ _ n M hs r V z Γ hΓ hQ hI hN
  let Γ' := Γ ⊓ V.domainStabilizer z
  have hΓ' : V.monodromyGroup z ≤ Γ' := le_inf hΓ (V.monodromy_le_domainStabilizer hs z)
  have hl : V.DomainLevel hs z Γ' := ⟨V.preservesDomain_iff.mpr inf_le_right,
    V.integralGenericGroup_relIndex hs z (fun t ht => hI t ht.1) (fun t ht => hQ t ht.1)
      (fun t ht => hN t ht.1)⟩
  obtain ⟨E, he⟩ := V.exists_stabilizer_identification hs hQ hN
  have hp : ∀ x, E.homeo (V.hodgePeriodMap hΓ hs x) = V.hodgePeriodMap hΓ' hs x :=
    Variation.hodgePeriodMap_eq_of_transport he (fun _ _ => (one_mul _).symm)
  exact (Variation.hodgeConclusion_iff hs rfl (Variation.hodgePreimage_eq_of_identification he hp)).mpr
    (h X n M hs r V z Γ' hΓ' hl)

theorem domainFiniteness_iff_hodgeFiniteness : DomainFiniteness ↔ HodgeFiniteness :=
  ⟨DomainFiniteness.hodge, HodgeFiniteness.domain⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)
include hs hl

/-- Emptiness holds in the original quotient. -/
theorem domainConclusion_of_small (h : r ≤ 3 ∨ V.data.p (whole X) = 0 ∨ V.data.a (whole X) ≤ 1) :
    V.chosenImageNumerical hΓ = ∅ ∧ V.chosenCombined hΓ (V.hodgeSingular hΓ) = ∅ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  have hd := P.lattice.data_eq hs
  obtain ⟨hn, hc⟩ := hodgeClasses_eq hs hd.symm (P.preimage_eq hΓ)
  rw [hn, hc, P.conclusion_iff hΓ]
  exact (P.lattice.variation hs).hodgeConclusion_of_small _ P.isometry P.integral P.normalizes hs (hd.symm ▸ h)

theorem domainSingular_preimage_ne_univ_compact (hk : M.ClassicallyCompact) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let W := P.lattice.variation hs
  rw [P.preimage_eq hΓ, W.hodgeSingular_eq _ P.isometry P.normalizes hs]
  exact W.periodSingular_preimage_ne_univ_compact _ P.isometry P.integral hs hk

/-- The bound is measured in the original lattice. -/
theorem domainConclusion_iff_boundedBasisHeights (hk : M.ClassicallyCompact) :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      V.BoundedBasisHeights z (V.chosenMaxima hΓ (V.hodgeSingular hΓ)) := by
  rw [V.chosenConclusion_iff_boundedBasisHeights hΓ hs (V.closedTransported_of_projective hs.2 hk.projective),
    and_iff_left (V.domainSingular_preimage_ne_univ_compact hs hΓ hl hk)]

end Variation
end ZilberPink.Coordinates
