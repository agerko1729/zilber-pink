import ZilberPink.ArithmeticLattice
import ZilberPink.DomainConjugation
import ZilberPink.HodgeCoordinates
import ZilberPink.HodgeIdentification
import ZilberPink.IntegralGeneric
import ZilberPink.RemarkingData

/-!
# An integral presentation of the chosen rational quotient

A finite-index intersection with integral points of the generic
group suffices. The new lattice and polarization are simultaneous
for the entire variation. The homeomorphism preserves the relative
holomorphic germs even when the action has stabilizers.
-/

namespace ZilberPink.Coordinates.Variation

open Set DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (z : X) (Γ : Subgroup (RationalChange r))

/-- The group preserves the domain and a finite-index subgroup
consists of integral points of the generic group. There is no
index requirement in the reverse direction. -/
def DomainLevel : Prop :=
  V.PreservesDomain z Γ ∧ (V.integralGenericGroup hs z).relIndex Γ ≠ 0

/-- A rational change of marking and polarization. The full
chosen group is conjugated, so its flag identifications are retained. -/
structure IntegralPresentation where
  lattice : V.ReferenceLattice z
  isometry : ∀ e ∈ lattice.e.conjugateGroup Γ, ∀ v u,
    pairing ((lattice.variation hs).Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing ((lattice.variation hs).Q z) v u
  integral : ∀ e ∈ lattice.e.conjugateGroup Γ, e.integral
  normalizes : ∀ e ∈ lattice.e.conjugateGroup Γ,
    MapsTo e.act ((lattice.variation hs).genericGroup z) ((lattice.variation hs).genericGroup z)
  identification : Identification Γ (V.hodgeDomain z)
    (lattice.e.conjugateGroup Γ) ((lattice.variation hs).hodgeDomain z)
  acts : identification.ActsBy lattice.e

variable {z Γ}

theorem exists_integralPresentation (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ) : Nonempty (V.IntegralPresentation hs z Γ) := by
  obtain ⟨D, hQ, hI, hN⟩ := V.exists_referenceLattice hs hΓ hl.1
    (H := V.integralGenericGroup hs z) (fun _ he => ⟨he.2, he.1⟩) hl.2
  let W := D.variation hs
  obtain ⟨E, he⟩ := exists_identification D.e (D.frames_hodgeDomain_eq hs).symm
    (V.isQuotientMap_hodgeDomain hs hl.1) (W.isOpenQuotientMap_hodgeDomain hQ hN hs).isQuotientMap
  exact ⟨⟨D, hQ, hI, hN, E, he⟩⟩

namespace IntegralPresentation

variable {V hs} (P : V.IntegralPresentation hs z Γ) (hΓ : V.monodromyGroup z ≤ Γ)

theorem periodMap_eq (x : M.Points) :
    P.identification.homeo (V.hodgePeriodMap hΓ hs x) =
      (P.lattice.variation hs).hodgePeriodMap (P.lattice.monodromyGroup_le hs hΓ) hs x :=
  hodgePeriodMap_eq_of_transport P.acts (fun _ γ => P.lattice.transportedFrame hs γ) x

theorem preimage_eq :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ =
      (P.lattice.variation hs).chosenPeriodMap (P.lattice.monodromyGroup_le hs hΓ) ⁻¹'
        (P.lattice.variation hs).hodgeSingular (P.lattice.monodromyGroup_le hs hΓ) :=
  hodgePreimage_eq_of_identification P.acts (P.periodMap_eq hΓ)

theorem conclusion_iff :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔
      (P.lattice.variation hs).ChosenConclusion (P.lattice.monodromyGroup_le hs hΓ)
        ((P.lattice.variation hs).hodgeSingular (P.lattice.monodromyGroup_le hs hΓ)) :=
  hodgeConclusion_iff hs (P.lattice.data_eq hs).symm (P.preimage_eq hΓ)

end IntegralPresentation
end ZilberPink.Coordinates.Variation
