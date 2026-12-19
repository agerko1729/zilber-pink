import ZilberPink.PeriodIdentityFree
import ZilberPink.ProperSingularCover

/-!
# A dominant pullback suffices for the singular preimage
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

/-- Only the source of the dominant regular map needs a compact presentation. -/
def FreeDominant (V : Variation M r) : Prop :=
  ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f) (t : B.X),
    DenseRange f ∧ B.M.HasCrossingCover ∧
    ∀ e ∈ (V.pullback hf).monodromyGroup t, IsOfFinOrder e → e = 1

theorem FreeDominant.closed_singular (hv : V.FreeDominant) (hs : M.Smooth) (hp : ProperSingularGeometry)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ) ∧
      V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ := by
  obtain ⟨B,f,hf,t,hd,hc,ht⟩ := hv
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let D := P.lattice
  let W := D.variation hs
  let G := D.e.conjugateGroup Γ
  have h : W.monodromyGroup z ≤ G := D.monodromyGroup_le hs hΓ
  have h' := (D.identityTransport hs (f t)).mono.trans h
  have hL := (D.level_constant hs (f t)).mpr (P.domainLevel hl)
  rw [P.preimage_eq hΓ,← D.singular_constant hs h' h]
  have hT := (W.pullback_monodromyGroup_le hf t).trans h'
  have hU := (W.pullback_domainLevel_iff hf hs B.smooth hd t G).mpr hL
  obtain ⟨hh,hB⟩ := (W.pullback hf).geometry_and_companion_of_free B.smooth hp hT hU hc
    (D.free_pullback hs hf t ht)
  refine ⟨HasPeriodCompanion.closed W h' (W.hasPeriodCompanion_of_pullback hf hs B.smooth hd h' hT hB) hs hL,
    fun he => hh.2.2 ?_⟩
  rw [W.pullback_domainSingular_preimage hf hs B.smooth h' hT (hf.denseRange_onPoints_of_dense hd),he,preimage_univ]

end
end ZilberPink.Coordinates.Variation
