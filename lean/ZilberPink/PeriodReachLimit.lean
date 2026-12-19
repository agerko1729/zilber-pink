import ZilberPink.PeriodReachPoints
import ZilberPink.CrossingRun

/-!
# Recovering the prescribed limit in the period quotient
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

theorem period_torus_limit {f : Vec d → X} {F : Ultrafilter X}
    (hf : ∀ u ∈ Metric.ball 0 1, u ∈ torus d → M.AnalyticSource f u)
    (hF : (F : Filter _) ≤ Filter.map f (𝓝[torus d] 0))
    (ht : Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point) (F : Filter _) (𝓝 b)) :
    Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[torus d] 0) (𝓝 b) := by
  letI := V.t2Space_domain hs hΓ hl
  have hc : PuncturedCube.Holomorphic M f := by
    intro u hu
    have hh : u ∈ Metric.ball 0 1 :=
      mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i => (hu i).2)
    exact hf u hh (fun i => (hu i).1) (fun t => u+t) (analyticAt_const.add analyticAt_id) (add_zero _)
  have hreg : 𝓝[torus d] (0 : Vec d) ≤ 𝓝[PuncturedCube.region d] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with u hu ht i
    exact ⟨hu i,(norm_le_pi_norm _ _).trans_lt (mem_ball_zero_iff.mp ht)⟩
  have hcl : MapClusterPt b (𝓝[PuncturedCube.region d] 0) (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) := by
    apply mapClusterPt_iff_frequently.mpr
    intro U hu hn
    exact (ht.eventually hu).frequently (hF (hreg hn))
  obtain ⟨c,hd⟩ := V.period_limit_of_finiteTurns hs hΓ hl hc
    (V.finiteTurns_of_cluster_hodgePeriod hc hΓ hs hl hcl) (A := torus d)
    ((Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self zero_lt_one)).mono
      fun t ht hu => ProjectiveModel.AnalyticSource.continuousAt (hf t ht hu))
  have he : c = b := tendsto_nhds_unique
    (show Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point) (F : Filter _) (𝓝 c) from fun _ h => hF (hd h)) ht
  rwa [he] at hd
end
end ZilberPink.Coordinates.Variation
