import ZilberPink.CompactPeriodImage
import ZilberPink.FlatFlag
import ZilberPink.CurveCriterion

/-!
# Constant period images of irreducible subvarieties

On the dense regular open the vanishing of the period rank
forces local constancy. Continuity in the Hausdorff quotient
by actual monodromy extends the equality to singular points.
Any larger rational quotient gives the same zero-rank test.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X}
  {x y z : X} {Γ : Subgroup (RationalChange r)}

attribute [local instance] ProjectiveModel.pathConnected_points

private theorem near_periodMap_of_period_zero (hp : V.data.p Y = 0)
    (L : M.LocalPlot (Y : Set X) x d) (hx : x ∈ (Y : Set X)) (z : X) :
    M.Near x (fun y => y ∈ (Y : Set X) → V.periodMap z y = V.periodMap z x) := by
  have hi := V.covers (L.g 0)
  obtain ⟨B, hb⟩ := V.transversality _ _ _ L.plot (L.plot.eventually_of_near (V.openPatch _ _ hi))
  obtain ⟨e, he⟩ := V.plot_in_marked_fiber L.plot hi hb
    (PathConnectedSpace.somePath (M.point (L.g 0)) (M.point z))
  let C : InvertibleFrame r := ⟨e.l * B 0, he.self_of_nhds.1⟩
  have hc := (V.periodMap_eq_periodClass_iff z (L.g 0) C).mpr he.self_of_nhds.2
  rw [L.center] at hc
  apply L.near_on_of_eventually hx
  filter_upwards [he, hb.flags, V.eventually_step_eq_of_period_zero hp L.plot L.lands hi] with t ht hb' hf
  rw [hc, V.periodMap_eq_periodClass_iff]
  obtain ⟨γ, hγ⟩ := ht.2
  refine ⟨γ, fun p => ?_⟩
  have hh : step V.label (B t) p = step V.label (B 0) p :=
    (hb'.2 p).trans ((hf p).trans (hb.flags.self_of_nhds.2 p).symm)
  calc
    _ = e.l.mulVec '' step V.label (B 0) p := columnSpace_mul _ _ _
    _ = step V.label (e.l * B t) p := by rw [← hh]; exact (columnSpace_mul _ _ _).symm
    _ = _ := hγ p

theorem periodMap_constant_on (z : X) (hs : M.Smooth) (hp : V.data.p Y = 0)
    (hx : x ∈ (Y : Set X)) (hy : y ∈ (Y : Set X)) : V.periodMap z x = V.periodMap z y := by
  obtain ⟨D, hD, hn, hreg⟩ := M.generic_immersedPlot Y
  let S := M.value ⁻¹' ((Y : Set X) \ D)
  letI : PreconnectedSpace S := Subtype.preconnectedSpace (M.isPreconnected_diff hD)
  let P := fun u : S => V.periodMap z (M.value u.val)
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    obtain ⟨L⟩ := hreg (M.value u.val) u.property.1 u.property.2
    have ht : ∀ᶠ v in 𝓝 u.val, M.value v ∈ (Y : Set X) → V.periodMap z (M.value v) = P u :=
      (M.eventually_point_iff (M.value u.val) _).mpr
        (V.near_periodMap_of_period_zero hp L.toLocalPlot u.property.1 z)
    filter_upwards [(continuous_subtype_val.tendsto u).eventually ht] with v hv
    exact hv v.property.1
  obtain ⟨u, hu, hu'⟩ := not_subset.mp hn
  let G := V.monodromyGroup z
  let f := V.polarizedPeriodMap (z := z) (Γ := G) le_rfl
  letI := V.t2Space_polarizedMonodromy z
  have hc : IsClosed (f ⁻¹' {f (M.point u)}) :=
    isClosed_singleton.preimage (V.continuous_polarizedPeriodMap le_rfl hs)
  have hsub : S ⊆ f ⁻¹' {f (M.point u)} := by
    intro v hv
    have he := hl.apply_eq_of_preconnectedSpace ⟨v, hv⟩ ⟨M.point u, hu, hu'⟩
    apply PolarizedQuotient.forget_injective G
    simp only [f, V.forget_polarizedPeriodMap, M.value_point]
    exact congrArg (V.toFlagQuotient le_rfl) he
  have hh := closure_minimal hsub hc
  rw [show closure S = M.value ⁻¹' (Y : Set X) from M.closure_diff hD hn] at hh
  have hf : f (M.point x) = f (M.point y) := (hh (a := M.point x) hx).trans (hh (a := M.point y) hy).symm
  have he := congrArg (PolarizedQuotient.forget G) hf
  simp only [f, V.forget_polarizedPeriodMap, M.value_point] at he
  exact (V.toFlagQuotient_monodromy_bijective z).1 he

variable (hΓ : V.monodromyGroup z ≤ Γ)

theorem chosenPeriodMap_constant_on (hs : M.Smooth) (hp : V.data.p Y = 0)
    (hx : x ∈ (Y : Set X)) (hy : y ∈ (Y : Set X)) :
    V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y :=
  congrArg (V.toFlagQuotient hΓ) (V.periodMap_constant_on z hs hp hx hy)

theorem period_eq_zero_of_chosenPeriodMap_constant
    (h : ∀ x ∈ (Y : Set X), ∀ y ∈ (Y : Set X), V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y) :
    V.data.p Y = 0 := by
  letI := M.t1
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  have he : V.chosenPeriodMap hΓ '' (Y : Set X) = V.chosenPeriodMap hΓ '' (point x : Set X) := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨x, rfl, h x hx y hy⟩
    · exact image_mono (singleton_subset_iff.mpr hx)
  have hg : V.chosenImage hΓ Y = V.chosenImage hΓ (point x) := by
    unfold chosenImage
    rw [he]
  have hr := V.chosenImage_isGreatest hΓ Y
  rw [hg] at hr
  exact (hr.unique (V.chosenImage_isGreatest hΓ (point x))).trans (V.period_point x)

theorem period_eq_zero_iff_chosenPeriodMap_constant (hs : M.Smooth) :
    V.data.p Y = 0 ↔ ∀ x ∈ (Y : Set X), ∀ y ∈ (Y : Set X), V.chosenPeriodMap hΓ x = V.chosenPeriodMap hΓ y :=
  ⟨fun hp _ hx _ hy => V.chosenPeriodMap_constant_on hΓ hs hp hx hy,
    V.period_eq_zero_of_chosenPeriodMap_constant hΓ⟩

end ZilberPink.Coordinates.Variation
