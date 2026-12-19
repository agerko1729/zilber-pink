import ZilberPink.PeriodReachCoord
import ZilberPink.PeriodCornerTransfer

/-!
# A cluster period over a unit box is the unique limiting period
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

theorem period_torus_cluster {f : Vec d → X}
    (hf : ∀ u ∈ Metric.ball 0 1, u ∈ torus d → M.AnalyticSource f u)
    (hb : MapClusterPt b (𝓝[torus d] 0) (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[torus d] 0) (𝓝 b) := by
  let P := V.hodgePeriodMap hΓ hs ∘ M.point
  let L := Filter.map f (𝓝[torus d] 0)
  haveI : NeBot (L ⊓ comap P (𝓝 b)) := neBot_inf_comap_iff_map.mpr (by
    rw [inf_comm,show Filter.map P L = Filter.map (P ∘ f) _ from Filter.map_map]
    exact hb)
  let F := Ultrafilter.of (L ⊓ comap P (𝓝 b))
  have hF : (F : Filter _) ≤ L ⊓ comap P (𝓝 b) := Ultrafilter.of_le _
  exact V.period_torus_limit hs hΓ hl hf (hF.trans inf_le_left) (map_le_iff_le_comap.mpr (hF.trans inf_le_right))

theorem period_box_cluster {I : Set (Fin d)} {f : Vec d → X} {u : Vec d}
    (hf : ∀ t ∈ box I, M.AnalyticSource f t) (hu : u ∈ Metric.ball 0 1)
    (hb : MapClusterPt b (𝓝[box I] u) (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)) :
    Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[box I] u) (𝓝 b) := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
  have hc (t) (h : t ∈ box I) : ContinuousAt q t :=
    (V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp (ProjectiveModel.AnalyticSource.continuousAt (hf t h))
  obtain ⟨r,hr,he⟩ := exists_around (I := I) hu
  have ha : ∀ t ∈ Metric.ball 0 1, t ∈ torus d → M.AnalyticSource (f ∘ around u r) t := by
    intro t h h' l p hp hp'
    exact hf _ (he ⟨h,fun i _ => h' i⟩) _ ((analytic_around u t r).comp_of_eq hp hp') (congrArg _ hp')
  have h := V.period_torus_cluster hs hΓ hl ha (transfer_cluster hr hc hb)
  intro S hS
  obtain ⟨D,hD,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset hS
  exact eventually_nhdsWithin_iff.mpr ((transfer_closed (q := q) hr hcl (h.eventually hD)).mono
    fun _ hv ht => hsub (hv (hc _ ht)))
end
end ZilberPink.Coordinates.Variation
