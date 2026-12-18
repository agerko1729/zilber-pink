import ZilberPink.ChosenAnalytic
import ZilberPink.FlagSlice
import ZilberPink.PeriodZero
import ZilberPink.SmoothPeriod

/-!
# A nonconstant holomorphic germ through each lifted period

A positive period rank forces the filtration to vary near every
point, even when its differential vanishes there. Transport a
local frame along paths and read the flags in a lowering slice.
-/

namespace ZilberPink.Coordinates.Variation

open Filter LowerGauge Set
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r d : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {x z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)

private theorem period_zero_of_locally_fixed (hs : M.Smooth)
    (A : M.LocalPlot (whole X : Set X) x d) {B : Vec d → Mat r}
    (hB : HorizontalFrame V.label (V.H x ∘ A.g) B)
    (he : ∀ᶠ t in 𝓝 0, ∀ p, step V.label (B t) p = step V.label (B 0) p) :
    V.data.p (whole X) ≤ 0 := by
  apply (V.periodBoundGerm_iff_smooth hs (Y := whole X) (mem_univ x) 0).mp
  apply (V.periodBoundGerm_iff_local_rank A (V.covers x) hB).mpr
  filter_upwards [he.eventually_nhds, V.eventually_marked_local_plot A (V.covers x) hB] with t ht hb
  let D := fun s => B (t + s)
  have hc : Tendsto (fun s : Vec d => t + s) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const.add continuous_id :
      Continuous (fun s : Vec d => t + s)).tendsto 0
  have hf : ∀ᶠ s in 𝓝 0, ∀ p, step V.label (D s) p = step V.label (D 0) p := by
    filter_upwards [hc.eventually ht] with s h p
    simpa only [D, add_zero] using (h p).trans (ht.self_of_nhds p).symm
  have hD := hb.2.2.2
  have hd : (D 0).det ≠ 0 := hD.flags.self_of_nhds.1
  have hr : flagRank V.label D = 0 := (flagRank_eq_zero_iff hd).mpr
    (eq_univ_of_forall fun v => tangent_of_fixed_flag _ _ hD.analytic hd hf v)
  change (flagRank V.label D : ℤ) ≤ 0
  rw [hr, Nat.cast_zero]

theorem exists_varying_slice (hs : M.Smooth) (hp : 0 < V.data.p (whole X)) (x : X) :
    ∃ (C : InvertibleFrame r) (l : ℕ) (f : Vec l → Mat r),
      V.chosenPeriodMap hΓ x = flagClass V.label Γ C ∧ AnalyticAt ℂ f 0 ∧ f 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, f t ∈ flagSlice V.label (V.chosenImage hΓ (whole X)) C.val) ∧
      ∃ᶠ t in 𝓝 0, f t ≠ 1 := by
  letI := M.pathConnected_points
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  let A : M.LocalPlot (whole X : Set X) x _ := P
  have h₀ : A.g 0 ∈ V.patch x := A.center.symm ▸ V.covers x
  obtain ⟨B, hB⟩ := V.transversality _ _ _ A.plot (A.plot.eventually_of_near (V.openPatch x _ h₀))
  let η := PathConnectedSpace.somePath (M.point (A.g 0)) (M.point z)
  obtain ⟨e, he⟩ := V.plot_in_marked_fiber A.plot h₀ hB η
  let F := fun t => e.l * B t
  have hF : AnalyticAt ℂ F 0 := by
    change AnalyticAt ℂ (fun t i j => F t i j) 0
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr
      (analytic_mul_frame (A := fun _ => e.l) (fun _ _ => analyticAt_const) hB.analytic i)
  let C : InvertibleFrame r := ⟨F 0, he.self_of_nhds.1⟩
  let f := sliceCoordinates V.label C.val ∘ F
  have hsl := hF.continuousAt.tendsto.eventually (eventually_sliceCoordinates V.label C.property)
  have hx := (V.periodMap_eq_periodClass_iff z (A.g 0) C).mpr he.self_of_nhds.2
  rw [A.center] at hx
  refine ⟨C, _, f, congrArg (V.toFlagQuotient hΓ) hx,
    (analytic_sliceCoordinates V.label C.property).comp_of_eq hF rfl,
    sliceCoordinates_self V.label C.property, ?_, ?_⟩
  · filter_upwards [he, hsl] with t ht hu
    refine ⟨hu.1, hu.2.1, V.periodImage_subset_chosenImage hΓ _ ?_⟩
    obtain ⟨γ, hγ⟩ := ht.2
    refine ⟨?_, A.g t, mem_univ _, γ, fun p => (hu.2.2 p).trans (hγ p)⟩
    rw [Matrix.det_mul]
    exact mul_ne_zero C.property hu.1
  · by_contra! hd
    apply not_le_of_gt hp
    apply V.period_zero_of_locally_fixed hs A hB
    filter_upwards [hd, hsl] with t ht hu p
    have h : step V.label (C.val * f t) p = step V.label (F t) p := hu.2.2 p
    rw [ht, mul_one] at h
    have hm : e.l.mulVec '' step V.label (B t) p = e.l.mulVec '' step V.label (B 0) p :=
      (columnSpace_mul _ _ _).symm.trans (h.symm.trans (columnSpace_mul _ _ _))
    exact (Set.image_injective.mpr (Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e.det_left_ne_zero)))) hm

end ZilberPink.Coordinates.Variation