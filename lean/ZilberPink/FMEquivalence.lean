import ZilberPink.FMFixed
import ZilberPink.ChosenPeriodZero

/-!
# Zero period rank and finite monodromy

Zero period rank forces every monodromy element to preserve
the reference filtration. The integral isometries preserving
a polarized filtration form a finite set. This direction
does not require compactness.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z x : X}

include hs in
theorem step_transported_eq_of_period_zero (hp : V.data.p (whole X) = 0)
    (η : Path (M.point x) (M.point z)) (p : ℤ) :
    step V.label (V.transportedFrame η).val p = step V.label (V.H z z) p := by
  let γ := η.symm
  let K := V.monodromyGroup z
  have hQ : ∀ e ∈ K, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u := by
    rintro _ ⟨δ, rfl⟩
    exact V.transportChange_isometry δ
  have hI : ∀ e ∈ K, e.integral := by
    rintro _ ⟨δ, rfl⟩
    exact V.transportChange_integral δ
  let F := fun t => step V.label (V.returningFrame γ t) p
  have hc : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    obtain ⟨B, hB, he⟩ := V.returningFrame_local hs γ t
    have hi : ∀ᶠ u in 𝓝 t, B u ∈ V.chosenImage (z := z) le_rfl (whole X) := by
      filter_upwards [he] with u hu
      apply V.periodImage_subset_chosenImage le_rfl
      refine ⟨hu.1, M.value (γ u), mem_univ _, (initialPath γ u).symm, fun q => ?_⟩
      rw [hu.2, V.returningFrame_eq]
      exact V.step_transportedFrame _ q
    have ht := V.eventually_step_eq_of_period_zero_chosen (z := z) le_rfl hs hp hQ hI hi.self_of_nhds
    filter_upwards [he, hi, hB.tendsto.eventually ht] with u hu hi h
    exact (hu.2 p).symm.trans ((h hi p).trans (he.self_of_nhds.2 p))
  simpa only [F, returningFrame_one, returningFrame_zero, γ, Path.symm_symm] using
    hc.apply_eq_of_preconnectedSpace 1 0

include hs in
theorem finite_monodromy_of_period_zero (hp : V.data.p (whole X) = 0) (z : X) :
    (V.monodromyGroup z : Set (RationalChange r)).Finite := by
  apply (finite_integralFlagStabilizer (V.polarized z z (V.covers z)).mem_polarizedFrames).subset
  rintro _ ⟨γ, rfl⟩
  exact ⟨V.transportChange_integral γ, V.transportChange_isometry γ, fun p =>
    (V.step_transportedFrame γ p).symm.trans (V.step_transported_eq_of_period_zero hs hp γ p)⟩

include hs in
theorem period_zero_iff_finite_monodromy (hk : M.ClassicallyCompact) (z : X) :
    V.data.p (whole X) = 0 ↔ (V.monodromyGroup z : Set (RationalChange r)).Finite :=
  ⟨fun hp => V.finite_monodromy_of_period_zero hs hp z, V.period_eq_zero_of_finite_monodromy hs hk⟩

end ZilberPink.Coordinates.Variation
