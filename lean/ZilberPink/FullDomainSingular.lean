import ZilberPink.DenseDomainRegular
import ZilberPink.RemarkingLevel
import ZilberPink.SpecialCountStrata
import ZilberPink.StabilizerSpecial
import ZilberPink.StabilizerStrata
import ZilberPink.DomainImageDimension

/-!
# The singular locus when the closure fills the domain

The singular preimage is a union of whole special subvarieties
if the upper stabilizer counts are algebraic. The conclusion
uses the chosen quotient, with its possible ramification.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth}
    {z : X} {Γ : Subgroup (RationalChange r)}

namespace IntegralPresentation

variable (P : V.IntegralPresentation hs z Γ)

theorem domainLevel (hl : V.DomainLevel hs z Γ) :
    (P.lattice.variation hs).DomainLevel hs z (P.lattice.e.conjugateGroup Γ) := by
  refine ⟨?_, (P.lattice.variation hs).integralGenericGroup_relIndex hs z P.integral P.isometry P.normalizes⟩
  rw [preservesDomain_iff, P.lattice.domainStabilizer_eq hs]
  exact P.lattice.e.conjugateGroup_mono (V.preservesDomain_iff.mp hl.1)

theorem dense_image (hΓ : V.monodromyGroup z ≤ Γ) {Y : Subvariety X}
    (hd : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y) = univ) :
    closure ((P.lattice.variation hs).domainPeriodImage (P.lattice.monodromyGroup_le hs hΓ)
      ((P.lattice.variation hs).hodgeDomain z) Y) = univ := by
  rw [← P.periodImage_eq hΓ Y, ← P.identification.homeo.image_closure, hd,
    image_univ_of_surjective P.identification.homeo.surjective]

end IntegralPresentation

variable (V hs) (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
    (hd : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ)
include hs hl hd

/-- No numerical condition on the period rank is needed here. -/
theorem special_singular_of_dense
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hc : ∀ k, IsClosed {x | k ≤ V.periodStabilizerCount hΓ x}) :
    let A := V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ
    FiniteLocus (V.data.special ∩ inside A) ∧ locus (V.data.special ∩ inside A) = A :=
  M.finiteLocus_of_count_strata hc (V.special_periodStabilizerCount hΓ hQ hI hs)
    (V.isClosed_domainSingular_preimage_classical hs hΓ hl)
    (V.near_hodgeSingular_of_count hs hΓ hQ hI (V.normalizes_of_preserves_domain hs z hl.1) hd)

theorem fullConclusion_of_special_singular (hp : V.data.p (whole X) = V.data.a (whole X))
    (h : let A := V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ
      FiniteLocus (V.data.special ∩ inside A) ∧ locus (V.data.special ∩ inside A) = A) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) := by
  have h₀ := V.chosen_empty_of_tests hΓ hs (T := ∅) rfl (V.imageNumerical_empty_of_full hs hp.ge z)
  have he : V.chosenCombined hΓ (V.hodgeSingular hΓ) =
      V.data.special ∩ inside (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) := by
    simp only [chosenCombined, h₀.1, empty_union, V.pathSpecial_eq_smooth hs, image_subset_iff]
    rfl
  have hg : locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) =
      V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ := (congrArg locus he).trans h.2
  exact ⟨h₀.1, hg, h₀.2.2.1, he.symm ▸ h.1, hg.symm ▸ V.domainSingular_preimage_ne_univ_of_dense hs hΓ hl hd⟩

end ZilberPink.Coordinates.Variation
