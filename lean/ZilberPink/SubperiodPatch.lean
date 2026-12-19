import ZilberPink.SubperiodRank
import ZilberPink.PeriodReachPatch

/-!
# Compact image germs from pullback periods at arbitrary limits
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

variable [IrreducibleSpace T] {f : T → X} (hf : N.RegularInCharts M f) (ht : N.Smooth)

include ht


theorem subperiod_patch_of_ultra (L : EmbeddingChart b k) {F : Ultrafilter (Vec k)}
    (hF : (F : Filter _) ≤ 𝓝 (L.coord b))
    (hS : L.coord '' (range (V.chartPeriod hs hΓ ∘ f) ∩ L.region) ∈ F) :
    ∃ P : ImagePatch k, P.rank ≤ (V.data.p (hf.imageClosure (whole T))).toNat ∧
      P.region ⊆ L.coord '' (closure (range (V.chartPeriod hs hΓ ∘ f)) ∩ L.region) ∧ P.core ∈ F := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  obtain ⟨G,hu,hG⟩ := V.lift_subperiod_ultra hs hΓ f L hF hS
  obtain ⟨d,g,hg,hq⟩ := N.exists_torus_lift G
  have hfg : ∀ u ∈ Metric.ball 0 1, u ∈ torus d → M.AnalyticSource (f ∘ g) u :=
    fun u hb hu _ s h₁ h₂ => hf.preservesPlots (hq u hb hu s h₁ h₂)
  have hi : (G.map f : Filter _) ≤ Filter.map (f ∘ g) (𝓝[torus d] 0) := by
    rw [Ultrafilter.coe_map,← Filter.map_map]
    exact map_mono hg
  have hj : Tendsto (V.chartPeriod hs hΓ) (G.map f : Filter _) (𝓝 b) := by
    rw [Tendsto,Ultrafilter.coe_map,Filter.map_map]
    exact hu
  have h := V.period_torus_limit hs hΓ hl hfg hi hj
  obtain ⟨a,ha,_,he⟩ := V.period_torus_coord hs hΓ hl L hfg h
  have hm : (F : Filter _) ≤ Filter.map a (𝓝 0) := by
    rw [← hG]
    refine (map_mono hg).trans ?_
    rw [Filter.map_map]
    change Filter.map (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point ∘ f ∘ g) _ ≤ _
    rw [Filter.map_congr he]
    exact map_mono nhdsWithin_le_nhds
  have hA : ∀ᶠ t in 𝓝[torus d] 0, V.hodgePeriodMap hΓ hs (M.point (f (g t))) ∈ range (V.chartPeriod hs hΓ ∘ f) :=
    Eventually.of_forall fun t => ⟨g t,rfl⟩
  exact ImagePatch.of_lift ha hm (L.extend_coord h hA ha he) (V.subperiod_torus_rank hs hΓ hl hf ht L hq h he)
end
end ZilberPink.Coordinates.Variation
