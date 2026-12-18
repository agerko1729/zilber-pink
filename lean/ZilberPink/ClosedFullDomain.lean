import ZilberPink.FullDomainSingular
import ZilberPink.StabilizerCountStrata
import ZilberPink.DomainRankInterior

/-!
# Full period rank with a dense image and algebraic singular preimage

No arithmetic comparison families or algebraicity of Hodge loci
are needed under these two geometric assumptions. Closedness of
the image is sufficient for density at full rank.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} {z : X} {Γ : Subgroup (RationalChange r)}
    (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel hs z Γ)
include hs hl

/-- With dense period image, algebraicity of the singular
preimage forces all its components to be special. -/
theorem special_singular_iff_isClosed_of_dense
    (hd : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ) :
    let A := V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ
    (FiniteLocus (V.data.special ∩ inside A) ∧ locus (V.data.special ∩ inside A) = A) ↔ IsClosed A := by
  dsimp only
  constructor
  · rintro ⟨hf, he⟩
    exact he ▸ hf.2.2
  · intro ha
    obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
    let W := P.lattice.variation hs
    let hΓ' := P.lattice.monodromyGroup_le hs hΓ
    rw [P.preimage_eq hΓ] at ha ⊢
    rw [← P.lattice.data_eq hs]
    exact W.finiteLocus_of_stabilizer_strata hΓ' P.isometry P.integral hs ha
      (W.near_hodgeSingular_of_count hs hΓ' P.isometry P.integral P.normalizes (P.dense_image hΓ hd))

theorem domainConclusion_full_of_dense (hp : V.data.p (whole X) = V.data.a (whole X))
    (hd : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ)
    (ha : IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ)) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.fullConclusion_of_special_singular hs hΓ hl hd hp ((V.special_singular_iff_isClosed_of_dense hs hΓ hl hd).mpr ha)

end ZilberPink.Coordinates.Variation
