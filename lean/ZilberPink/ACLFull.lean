import ZilberPink.CompactCurve
import ZilberPink.SaturatedPeriod
import ZilberPink.DomainPullback
import ZilberPink.DomainCurves
import ZilberPink.ABPDescent

/-!
# Analytic sets containing the periods of a full-rank subvariety

The period image contains locally all nearby periods.
Pulling back the analytic equations permits continuation
on the smooth base, without a properness hypothesis.
-/

namespace ZilberPink.Coordinates.Variation

open Set DomainQuotient
noncomputable section

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include hl

theorem subset_analytic_of_full_period {A : Set (DomainQuotient Γ (V.hodgeDomain z))} (hA : AnalyticSubset A)
    (Y : Subvariety X) (hp : V.data.p (whole X) ≤ V.data.p Y)
    (hy : ∀ y ∈ (Y : Set X), V.hodgePeriodMap hΓ hs (M.point y) ∈ A) :
    V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X) ⊆ A := by
  obtain ⟨x,_,hn⟩ := V.near_periodMap_of_full_rank hs hp z
  have hh : M.Near x (fun u => V.hodgePeriodMap hΓ hs (M.point u) ∈ A) := by
    refine hn.mono fun u hu => ?_
    obtain ⟨w,hw,he,_⟩ := hu
    rw [← (V.hodgePeriodMap_eq_iff hs hΓ w u).mpr (congrArg (V.toFlagQuotient hΓ) he)]
    exact hy w hw
  have hb := ProjectiveModel.PlotAnalyticSet.subset_of_near (V.analytic_domain_preimage hs hΓ hl hA)
    (hs.2.analyticCover M.classicallyConnected) (mem_univ x) hh
  rw [V.hodgePeriodImage_eq hΓ hs]
  rintro _ ⟨y,_,rfl⟩
  exact hb (mem_univ (M.value y))

theorem closure_eq_of_full_period_map [TopologicalSpace T] [IrreducibleSpace T] {m : ℕ}
    {N : ProjectiveModel T m} {f : T → X} (hf : N.RegularInCharts M f)
    (hp : V.data.p (whole X) ≤ V.data.p (hf.imageClosure (whole T)))
    (ha : AnalyticSubset (closure (range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)))) :
    closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) =
      closure (range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) := by
  apply Subset.antisymm
  · refine closure_minimal (V.subset_analytic_of_full_period hs hΓ hl ha _ hp ?_) isClosed_closure
    intro x hx
    have ht : M.point x ∈ M.value ⁻¹' (hf.imageClosure (whole T) : Set X) := hx
    rw [hf.imageClosure_classical] at ht
    apply map_mem_closure (V.continuous_hodgePeriodMap hΓ hs) ht
    rintro _ ⟨_,⟨y,_,rfl⟩,rfl⟩
    exact mem_range_self y
  rw [V.hodgePeriodImage_eq hΓ hs]
  refine closure_mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨M.point (f x),mem_univ _,rfl⟩

end
end ZilberPink.Coordinates.Variation
