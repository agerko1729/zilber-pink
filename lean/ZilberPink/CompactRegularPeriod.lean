import Mathlib.Topology.Baire.LocallyCompactRegular
import ZilberPink.CenteredSlicePlot
import ZilberPink.RecenterSlice
import ZilberPink.BaireRetraction
import ZilberPink.HolomorphicRetraction
import ZilberPink.CountableModelCharts

/-!
# Regular attained periods on compact smooth bases

Every open set of frames meeting the lifted period image
contains a regular point where the quotient identifications
on the image preserve the flags. This gives a regular point
of the closed period image even for groups with torsion.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set PolarizedQuotient ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

private noncomputable def periodToImage (x : M.Points) : V.polarizedPeriodImage hΓ (whole X) :=
  ⟨V.polarizedPeriodMap hΓ x, M.value x, mem_univ _, (V.forget_polarizedPeriodMap hΓ x).symm⟩

private theorem periodToImage_surjective : Function.Surjective (V.periodToImage hΓ) := by
  rintro ⟨y, hy⟩
  rw [V.polarizedPeriodImage_eq_image] at hy
  obtain ⟨x, _, rfl⟩ := hy
  exact ⟨x, rfl⟩

variable (hs : M.Smooth) (hk : M.ClassicallyCompact)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)

include hQ in
private theorem exists_relativeSlice_plot {f : Vec d → X} (hf : M.Plot f)
    {C : polarizedFrames V.weight V.label (V.Q z)} {U : Set (Mat r)} (hU : U ∈ 𝓝 C.val)
    (hc : V.polarizedPeriodMap hΓ (M.point (f 0)) = PolarizedQuotient.mk Γ C) :
    ∃ F : Vec d → Mat r, AnalyticAt ℂ F 0 ∧ ∀ᶠ t in 𝓝 0,
      ∃ ht : F t ∈ relativeSlice C (V.polarizedPeriodImage hΓ (whole X)) U,
        relativeClass C _ U ⟨F t, ht⟩ = V.periodToImage hΓ (M.point (f t)) := by
  let A := V.polarizedPeriodImage hΓ (whole X)
  obtain ⟨F, hF, h₀, he⟩ := V.exists_centered_slice_plot hΓ hQ C hf hc
  have ht : Tendsto (fun t => C.val * F t) (𝓝 0) (𝓝 C.val) := by
    have h : ContinuousAt (fun t => C.val * F t) 0 := continuousAt_const.mul hF.continuousAt
    simpa only [h₀, mul_one] using h.tendsto
  refine ⟨F, hF, ?_⟩
  filter_upwards [he, ht.eventually hU] with t he ht
  have hv : {V.polarizedPeriodMap hΓ (M.point (f t))} ⊆ A :=
    singleton_subset_iff.mpr (V.periodToImage hΓ (M.point (f t))).property
  exact ⟨⟨image_mono (preimage_mono hv) he, ht⟩, Subtype.ext (lowerFrame_spec he).2.1⟩

include hs hk hQ hI in
theorem exists_retraction_lifted_period {W : Set (Mat r)} (ho : IsOpen W)
    (hn : ∃ C : polarizedFrames V.weight V.label (V.Q z),
      C.val ∈ W ∧ PolarizedQuotient.mk Γ C ∈ V.polarizedPeriodImage hΓ (whole X)) :
    ∃ D : polarizedFrames V.weight V.label (V.Q z),
      D.val ∈ W ∧ PolarizedQuotient.mk Γ D ∈ V.polarizedPeriodImage hΓ (whole X) ∧
      LocallySeparated (V.polarizedPeriodImage hΓ (whole X)) D ∧
      ∃ f : Mat r → Mat r, AnalyticAt ℂ f 1 ∧ ∀ᶠ T in 𝓝 1,
        f T ∈ slicePreimage Γ D univ (V.polarizedPeriodImage hΓ (whole X)) ∧
          (T ∈ slicePreimage Γ D univ (V.polarizedPeriodImage hΓ (whole X)) → f T = T) := by
  let A := V.polarizedPeriodImage hΓ (whole X)
  letI := t2Space (w := V.weight) (a := V.label) Γ hQ hI
  letI := isCompact_iff_compactSpace.mp (V.isCompact_polarizedPeriodImage hΓ hs hk (whole X))
  obtain ⟨U, hUW, hu, hi, D, hD, hA⟩ := exists_separated_open hQ hI ho hn
  let P : Set A := Subtype.val ⁻¹' (PolarizedQuotient.mk Γ '' (Subtype.val ⁻¹' U))
  have hp : IsOpen P := ((isOpenQuotientMap Γ hQ).isOpenMap _
    (hu.preimage continuous_subtype_val)).preimage continuous_subtype_val
  have hp' : P.Nonempty := ⟨⟨PolarizedQuotient.mk Γ D, hA⟩, D, hD, rfl⟩
  have hnm : ¬ IsMeagre (V.periodToImage hΓ '' (V.periodToImage hΓ ⁻¹' P)) := by
    rw [image_preimage_eq _ (V.periodToImage_surjective hΓ)]
    exact not_isMeagre_of_isOpen hp hp'
  obtain ⟨x, ⟨C, hC, heq⟩, hx⟩ := exists_nonmeagre_neighborhood_image hnm
  obtain ⟨L⟩ := hs.2.exists_local_plot (M.value x)
  have hc : V.polarizedPeriodMap hΓ (M.point (L.g 0)) = PolarizedQuotient.mk Γ C := by
    rw [L.center, M.point_value]
    exact heq.symm
  obtain ⟨F, hf, he⟩ := V.exists_relativeSlice_plot hΓ hQ L.plot (hu.mem_nhds hC) hc
  obtain ⟨O, hO, ho, h₀⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
  have hl : M.value ⁻¹' (L.g '' O) ∈ 𝓝 x := by
    apply (M.eventually_point_iff (M.value x) _).mpr
    apply L.near_of_eventually
    filter_upwards [ho.mem_nhds h₀] with t ht
    exact ⟨t, ht, rfl⟩
  have ht : V.periodToImage hΓ '' (M.value ⁻¹' (L.g '' O)) ⊆
      relativeClass C A U '' (Subtype.val ⁻¹' (F '' O)) := by
    rintro _ ⟨y, ⟨t, ht, heq⟩, rfl⟩
    obtain ⟨hm, he⟩ := (hO ht).2
    exact ⟨⟨F t, hm⟩, ⟨t, ht, rfl⟩, by rwa [heq, M.point_value] at he⟩
  obtain ⟨R, hR, g, hg, he⟩ := exists_retraction_of_nonmeagre_image
    (p := relativeClass C A U) continuous_relativeClass hi.injective_relativeClass ho
    (fun _ ht => (hO ht).1) (fun _ ht => (hO ht).2.choose) (fun h => hx _ hl (h.mono ht))
  obtain ⟨B, hb, hm, hf⟩ := exists_centered_retraction hu hR hg he
  exact ⟨B, hUW hb, hm, hi.locallySeparated (hu.mem_nhds hb), hf⟩

include hs hk hQ hI in
theorem exists_regular_lifted_period {W : Set (Mat r)} (ho : IsOpen W)
    (hn : ∃ C : polarizedFrames V.weight V.label (V.Q z),
      C.val ∈ W ∧ PolarizedQuotient.mk Γ C ∈ V.polarizedPeriodImage hΓ (whole X)) :
    ∃ D : polarizedFrames V.weight V.label (V.Q z),
      D.val ∈ W ∧ PolarizedQuotient.mk Γ D ∈ V.polarizedPeriodImage hΓ (whole X) ∧
      LocallySeparated (V.polarizedPeriodImage hΓ (whole X)) D ∧
      ∃ k, RegularAt (slicePreimage Γ D univ (V.polarizedPeriodImage hΓ (whole X))) 1 k ∧
        RegularQuotient (V.polarizedPeriodImage hΓ (whole X)) (PolarizedQuotient.mk Γ D) k := by
  obtain ⟨D, hd, hm, he, f, hf, hr⟩ := V.exists_retraction_lifted_period hΓ hs hk hQ hI ho hn
  let R : sliceDomain D univ := ⟨1, ⟨by simp, fun _ _ _ => rfl, by simp⟩, mem_univ _⟩
  have hh : sliceClass Γ D univ R = PolarizedQuotient.mk Γ D :=
    congrArg (PolarizedQuotient.mk Γ) (Subtype.ext (mul_one _))
  have h₁ : 1 ∈ slicePreimage Γ D univ (V.polarizedPeriodImage hΓ (whole X)) :=
    ⟨R, show sliceClass Γ D univ R ∈ _ by rwa [hh], rfl⟩
  obtain ⟨k, h⟩ := exists_regularAt_of_retraction h₁ hf hr
  exact ⟨D, hd, hm, he, k, h, regularQuotient_of_locallySeparated hQ he h⟩

end ZilberPink.Coordinates.Variation
