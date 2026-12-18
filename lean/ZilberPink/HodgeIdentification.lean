import ZilberPink.DomainGerms
import ZilberPink.HodgeQuotient
import ZilberPink.ChosenConclusion

/-!
# Invariance of the two atypical classes

Compare domain quotients of variations with the same data on
subvarieties. An identification by a rational change of marking
intertwining the period maps preserves the singular preimage.
It need not be defined on the ambient polarized quotients.
-/

namespace ZilberPink.Coordinates.Variation

open Set DomainQuotient

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) (hs : M.Smooth)

theorem mem_hodgeSingular_iff (x : X) :
    V.chosenPeriodMap hΓ x ∈ V.hodgeSingular hΓ ↔
      ¬ ∃ k, Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)))
        (V.hodgePeriodMap hΓ hs (M.point x)) k := by
  let y := V.hodgePeriodMap hΓ hs (M.point x)
  have hm : y ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) := by
    rw [V.hodgePeriodImage_eq hΓ hs]
    exact subset_closure ⟨M.point x, mem_univ _, rfl⟩
  have he : PolarizedQuotient.forget Γ y.val = V.chosenPeriodMap hΓ x :=
    (V.forget_polarizedPeriodMap hΓ _).trans (congrArg _ (M.value_point x))
  constructor
  · rintro ⟨t, ⟨_, ht⟩, he'⟩
    have hty : t = y := Subtype.ext (PolarizedQuotient.forget_injective Γ (he'.trans he.symm))
    rw [hty] at ht
    exact ht
  · exact fun h => ⟨y, ⟨hm, h⟩, he⟩

variable {V hΓ hs} {W : Variation M r} {Γ' : Subgroup (RationalChange r)}
    {hΓ' : W.monodromyGroup z ≤ Γ'}
    {E : Identification Γ (V.hodgeDomain z) Γ' (W.hodgeDomain z)} {e : RationalChange r}

theorem hodgePeriodMap_eq_of_transport (ha : E.ActsBy e)
    (hf : ∀ (x : X) (γ : Path (M.point x) (M.point z)),
      (W.transportedFrame γ).val = e.l * (V.transportedFrame γ).val) (x : M.Points) :
    E.homeo (V.hodgePeriodMap hΓ hs x) = W.hodgePeriodMap hΓ' hs x := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point (M.value x)) (M.point z)
  let B : V.hodgeDomain z := ⟨_, V.transportedFrame_mem_hodgeDomain hs γ⟩
  let C : W.hodgeDomain z := ⟨_, W.transportedFrame_mem_hodgeDomain hs γ⟩
  have he : E.frame B = C := Subtype.ext (Subtype.ext ((ha B).trans (hf _ γ).symm))
  exact (E.homeo_project B).trans (congrArg project he)

theorem hodgePreimage_eq_of_identification (ha : E.ActsBy e)
    (hp : ∀ x, E.homeo (V.hodgePeriodMap hΓ hs x) = W.hodgePeriodMap hΓ' hs x) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ = W.chosenPeriodMap hΓ' ⁻¹' W.hodgeSingular hΓ' := by
  have he : E.homeo '' closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) =
      closure (W.domainPeriodImage hΓ' (W.hodgeDomain z) (whole X)) := by
    rw [E.homeo.image_closure, V.hodgePeriodImage_eq hΓ hs, W.hodgePeriodImage_eq hΓ' hs, image_image]
    simp only [hp]
  ext x
  rw [mem_preimage, mem_preimage, V.mem_hodgeSingular_iff hΓ hs, W.mem_hodgeSingular_iff hΓ' hs]
  exact not_congr (exists_congr fun _ => ha.regular_iff he (hp (M.point x)))

theorem hodgeClasses_eq (hs : M.Smooth) (hd : V.data = W.data)
    (hp : V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ = W.chosenPeriodMap hΓ' ⁻¹' W.hodgeSingular hΓ') :
    V.chosenImageNumerical hΓ = W.chosenImageNumerical hΓ' ∧
      V.chosenCombined hΓ (V.hodgeSingular hΓ) = W.chosenCombined hΓ' (W.hodgeSingular hΓ') := by
  have hn : V.chosenImageNumerical hΓ = W.chosenImageNumerical hΓ' := by
    rw [V.chosenImageNumerical_eq, W.chosenImageNumerical_eq, V.imageNumerical_eq_smooth hs,
      W.imageNumerical_eq_smooth hs, hd]
  refine ⟨hn, ?_⟩
  simp only [chosenCombined, hn, V.pathSpecial_eq_smooth hs, W.pathSpecial_eq_smooth hs, hd,
    image_subset_iff, hp]

theorem hodgeConclusion_iff (hs : M.Smooth) (hd : V.data = W.data)
    (hp : V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ = W.chosenPeriodMap hΓ' ⁻¹' W.hodgeSingular hΓ') :
    V.ChosenConclusion hΓ (V.hodgeSingular hΓ) ↔ W.ChosenConclusion hΓ' (W.hodgeSingular hΓ') := by
  obtain ⟨hn, hc⟩ := hodgeClasses_eq hs hd hp
  rw [ChosenConclusion, ChosenConclusion, hn, hc]

end ZilberPink.Coordinates.Variation
