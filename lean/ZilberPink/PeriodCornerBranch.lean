import ZilberPink.PeriodCornerRange
import ZilberPink.PeriodCornerLimit
import ZilberPink.PeriodCornerAnalytic
import ZilberPink.LiftBranchOrder
import ZilberPink.ABUPresentation

/-!
# Period branches at actual and limiting parameters
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

open ProjectiveModel.TorusChart

def chartPeriod := V.hodgePeriodMap hΓ hs ∘ M.point

omit hl in
theorem range_chartPeriod : range (V.chartPeriod hs hΓ) = V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X) := by
  rw [V.domainPeriodImage_whole_eq_range hs hΓ]
  exact Subset.antisymm (by rintro _ ⟨t,rfl⟩;exact mem_range_self _)
    (by rintro _ ⟨t,rfl⟩;exact ⟨M.value t,rfl⟩)

omit hl in
theorem chartPeriod_continuous {f : Vec d → X} {t : Vec d} (hf : M.AnalyticSource f t) :
    ContinuousAt (V.chartPeriod hs hΓ ∘ f) t :=
  (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp (ProjectiveModel.AnalyticSource.continuousAt hf)

theorem chartPeriod_cluster (P : M.TorusChart) : ClusterTest univ (V.chartPeriod hs hΓ ∘ P.f) :=
  fun _ ht _ h => V.period_box_cluster hs hΓ hl P.source ht h

variable [Nonempty (DomainQuotient Γ (V.hodgeDomain z))]

theorem analytic_limit_chart (P : M.TorusChart) {t : Vec P.d} (ht : t ∈ usable (V.chartPeriod hs hΓ) P) :
    BranchAnalytic (value (V.chartPeriod hs hΓ) P) t := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  have h := V.chartPeriod_cluster hs hΓ hl P
  refine ⟨h.continuous ht,fun L hL => ?_⟩
  exact h.analytic (fun u hu => V.chartPeriod_continuous hs hΓ (P.source u hu)) ht L.isOpen hL L.continuous
    (fun u hu h => V.period_analytic_source hs hΓ hl L h (P.source u hu))
end
end ZilberPink.Coordinates.Variation
