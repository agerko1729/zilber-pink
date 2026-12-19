import ZilberPink.FAAlong

/-!
# Simultaneous propagation of filtration projections

Local persistence wherever specified values are achieved
implies persistence along every path to the reference point.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter SplitAnalytic FiniteMonodromy FixedPart unitInterval
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x z : X} {v : Vec r} {u : ℤ → Vec r}

theorem transported_projections_iff (hs : M.Smooth) (F : Finset ℤ)
    (h : ∀ (y : X) (η : Path (M.point y) (M.point z)),
      (∀ p ∈ F, V.transportedProjection η v p = u p) → M.Near y fun t =>
        ∀ p ∈ F, (projector V.label ((V.transportChange η).l * V.H y t) p).mulVec v = u p)
    (γ : Path (M.point x) (M.point z)) :
    (∀ p ∈ F, V.transportedProjection γ v p = u p) ↔
      ∀ p ∈ F, (projector V.label (V.H z z) p).mulVec v = u p := by
  let δ := γ.symm
  let P := fun t => ∀ p ∈ F, (projector V.label (V.returningFrame δ t) p).mulVec v = u p
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    by_cases ht : P t
    · let y := M.value (δ t)
      let η : Path (M.point y) (M.point z) := (initialPath δ t).symm
      have hv : ∀ p ∈ F, V.transportedProjection η v p = u p := by
        change ∀ p ∈ F, (projector V.label (V.returningFrame δ t) p).mulVec v = u p at ht
        rwa [V.returningFrame_eq] at ht
      have hn : ∀ᶠ a in 𝓝 (δ t), ∀ p ∈ F,
          (projector V.label ((V.transportChange η).l * V.H y (M.value a)) p).mulVec v = u p :=
        (M.eventually_point_iff y _).mpr (h y η hv)
      have he := (eventually_all_finset F).mpr (fun p _ => V.returning_projection_near δ t v p)
      filter_upwards [he, (δ.continuous.tendsto t).eventually hn] with s he h
      exact propext ⟨fun _ => ht, fun _ p hp => (he p hp).trans (h p hp)⟩
    · have hne := ht
      unfold P at hne
      push Not at hne
      obtain ⟨p, hp, hne⟩ := hne
      obtain ⟨B, hB, hC⟩ := V.returningFrame_local hs δ t
      have hc := continuousAt_projector hB hC (Eventually.of_forall (V.polarized_returningFrame δ)) p
      have hc' := continuousAt_mulVec (v := fun _ => v) hc continuousAt_const
      filter_upwards [hc'.eventually_ne hne] with s h
      exact propext ⟨fun he => (h (he p hp)).elim, fun he => (ht he).elim⟩
  have he := hl.apply_eq_of_preconnectedSpace 1 0
  simpa only [P, δ, returningFrame_one, returningFrame_zero, Path.symm_symm, transportedProjection] using iff_of_eq he

end ZilberPink.Coordinates.Variation
