import ZilberPink.PeriodCornerScale

/-!
# Transferring a cluster point to a translated punctured cube
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {Y : Type} [TopologicalSpace Y] {r : ℝ} {q : Vec n → Y} {C : Set Y} {b : Y}

theorem transfer_closed (hr : 0 < r) (hc : IsClosed C)
    (h : ∀ᶠ t in 𝓝[torus n] 0, q (around x r t) ∈ C) :
    ∀ᶠ v in 𝓝 x, ContinuousAt q v → q v ∈ C := by
  have ht : Tendsto (back x r) (𝓝 x) (𝓝 0) := by simpa using (analytic_back x x r).continuousAt.tendsto
  filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp h).eventually_nhds] with v hv hq
  have ha : Tendsto (q ∘ around x r) (𝓝 (back x r v)) (𝓝 (q v)) := by
    simpa only [around_back _ _ hr,comp_apply] using
      (hq.comp_of_eq (analytic_around x (back x r v) r).continuousAt (around_back x v hr)).tendsto
  exact hc.mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.mp (dense_torus _)).and_eventually hv).mono fun _ h => h.2 h.1) ha

theorem transfer_cluster {U : Set (Vec n)} (hr : 0 < r) (hq : ∀ t ∈ U, ContinuousAt q t)
    (hb : MapClusterPt b (𝓝[U] x) q) : MapClusterPt b (𝓝[torus n] 0) (q ∘ around x r) := by
  apply mapClusterPt_iff_frequently.mpr
  intro W hW hn
  obtain ⟨V,hv,ho,ht⟩ := mem_nhds_iff.mp hW
  have h : ∀ᶠ v in 𝓝[U] x, q v ∉ V := eventually_nhdsWithin_iff.mpr
    ((transfer_closed hr ho.isClosed_compl (hn.mono fun _ he h' => he (hv h'))).mono fun t ht hu => ht (hq t hu))
  exact mapClusterPt_iff_frequently.mp hb V (ho.mem_nhds ht) h

end ArcResolution
end
end ZilberPink.Coordinates
