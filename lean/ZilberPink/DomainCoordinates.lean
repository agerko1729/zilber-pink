import ZilberPink.IntegralPresentation
import ZilberPink.IdentificationParameter

/-!
# Topology and holomorphic tests at rational level

The use of an invariant lattice does not change the chosen
domain quotient. Its holomorphic functions can be tested
in parameters of the original flags before quotienting.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)
include hs hΓ hl

theorem t2Space_domain : T2Space (DomainQuotient Γ (V.hodgeDomain z)) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  exact P.identification.t2Space P.isometry P.integral

theorem isOpenQuotientMap_domain :
    IsOpenQuotientMap (project (Γ := Γ) (D := V.hodgeDomain z)) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  exact P.identification.isOpenQuotientMap P.isometry
    ((P.lattice.variation hs).hodgeDomain_locallySaturated P.isometry P.normalizes hs)

variable {C : V.hodgeDomain z} (L : Parameter C (V.data.a (whole X)).toNat)

theorem domainParameter_covers {U : Set (Vec (V.data.a (whole X)).toNat)} (hU : U ∈ 𝓝 0) :
    L.toQuotient Γ '' U ∈ 𝓝 (project (Γ := Γ) C) := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  exact L.covers_of_identification P.identification P.isometry
    ((P.lattice.variation hs).hodgeDomain_locallySaturated P.isometry P.normalizes hs) hU

/-- The germ extends to a quotient function holomorphic in
the flag chart. The extension is automatically invariant. -/
theorem holomorphic_iff_domainParameter {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Set (DomainQuotient Γ (V.hodgeDomain z))) (v : DomainQuotient Γ (V.hodgeDomain z) → F) :
    Holomorphic A (project C) v ↔ ∃ g : DomainQuotient Γ (V.hodgeDomain z) → F,
      AnalyticAt ℂ (g ∘ L.toQuotient Γ) 0 ∧ ∀ᶠ y in 𝓝 (project C), y ∈ A → g y = v y := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  exact L.holomorphic_iff_parameter_of_identification P.acts P.isometry
    ((P.lattice.variation hs).hodgeDomain_locallySaturated P.isometry P.normalizes hs) P.integral A v

end ZilberPink.Coordinates.Variation
