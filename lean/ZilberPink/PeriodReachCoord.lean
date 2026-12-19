import ZilberPink.PeriodReachRemovable
import ZilberPink.PeriodReachLimit
import ZilberPink.PeriodReachFull

/-!
# Holomorphic coordinates for a period limit on a punctured chart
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

theorem period_analytic_source {f : Vec d → X} {u : Vec d} (L : EmbeddingChart b k)
    (hu : V.hodgePeriodMap hΓ hs (M.point (f u)) ∈ L.region) (hf : M.AnalyticSource f u) :
    AnalyticAt ℂ (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) u := by
  let q := fun v => f (u + v)
  have hq : M.Plot q := hf (fun t => u+t) (analyticAt_const.add analyticAt_id) (add_zero _)
  have he : q 0 = f u := congrArg f (add_zero u)
  have hh := V.germAnalytic_of_domainHolomorphic hs hΓ hl (L.holomorphic _ hu)
  rw [← he] at hh
  have hv := (hh.plot hq).comp_of_eq (show AnalyticAt ℂ (fun v : Vec d => v-u) u from
    analyticAt_id.sub analyticAt_const) (sub_self u)
  simpa only [Function.comp_def,q,add_sub_cancel] using hv

theorem period_torus_coord {f : Vec d → X} (L : EmbeddingChart b k)
    (hf : ∀ u ∈ Metric.ball 0 1, u ∈ torus d → M.AnalyticSource f u)
    (ht : Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[torus d] 0) (𝓝 b)) :
    ∃ a : Vec d → Vec k, AnalyticAt ℂ a 0 ∧ a 0 = L.coord b ∧
      (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) =ᶠ[𝓝[torus d] 0] a := by
  apply removable_torus ((L.continuous b L.mem).tendsto.comp ht)
  filter_upwards [ht.eventually (L.isOpen.eventually_mem L.mem),eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with u hu hv hb
  exact V.period_analytic_source hs hΓ hl L hu (hf u hb hv)
end
end ZilberPink.Coordinates.Variation
