import ZilberPink.SubperiodFull
import ZilberPink.PeriodReachRank

/-!
# Ambient lifts preserve the rank bound of the subvariety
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

omit hl ht [IrreducibleSpace T] [TopologicalSpace T] in
theorem lift_subperiod_ultra (f : T → X) (L : EmbeddingChart b k) {F : Ultrafilter (Vec k)}
    (hF : (F : Filter _) ≤ 𝓝 (L.coord b))
    (hS : L.coord '' (range (V.chartPeriod hs hΓ ∘ f) ∩ L.region) ∈ F) :
    ∃ G : Ultrafilter T, Tendsto (V.chartPeriod hs hΓ ∘ f) (G : Filter _) (𝓝 b) ∧
      Filter.map (L.coord ∘ V.chartPeriod hs hΓ ∘ f) (G : Filter _) = F := by
  let p := V.chartPeriod hs hΓ ∘ f
  have hU : (L.coord ∘ p) '' (p ⁻¹' L.region) ∈ F := by
    apply mem_of_superset hS
    rintro _ ⟨_,⟨⟨x,rfl⟩,hx⟩,rfl⟩
    exact ⟨x,hx,rfl⟩
  let G := Ultrafilter.ofComapInfPrincipal hU
  have hm : Filter.map (L.coord ∘ p) (G : Filter _) = F :=
    congrArg (fun u : Ultrafilter (Vec k) => (u : Filter (Vec k))) (Ultrafilter.ofComapInfPrincipal_eq_of_map hU)
  have hg : ∀ᶠ t in (G : Filter _), p t ∈ L.region := Ultrafilter.ofComapInfPrincipal_mem hU
  refine ⟨G,?_,hm⟩
  have hv : Tendsto (L.coord ∘ p) (G : Filter _) (𝓝[L.coord '' L.region] (L.coord b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm.le.trans hF,hg.mono fun t ht => mem_image_of_mem _ ht⟩
  have hr := (L.continuous_recover _ (mem_image_of_mem _ L.mem)).tendsto.comp hv
  rw [L.left_inv b L.mem] at hr
  exact hr.congr' (hg.mono fun t ht => L.left_inv _ ht)

theorem subperiod_torus_rank (L : EmbeddingChart b k) {g : Vec d → T} {a : Vec d → Vec k}
    (hg : ∀ u ∈ Metric.ball 0 1, u ∈ torus d → N.AnalyticSource g u)
    (hv : Tendsto (V.chartPeriod hs hΓ ∘ f ∘ g) (𝓝[torus d] 0) (𝓝 b))
    (he : (L.coord ∘ V.chartPeriod hs hΓ ∘ f ∘ g) =ᶠ[𝓝[torus d] 0] a) :
    ∃ᶠ u in 𝓝 0, ∃ P : ImagePatch k, P.rank = (V.data.p (hf.imageClosure (whole T))).toNat ∧ ∀ᶠ v in 𝓝 u, a v ∈ P.region := by
  have hh := eventually_nhds_of_generic (he.filter_mono generic_le_torus)
  have hm : ∀ᶠ u in generic (0 : Vec d), ∃ P : ImagePatch k,
      P.rank = (V.data.p (hf.imageClosure (whole T))).toNat ∧ ∀ᶠ v in 𝓝 u, a v ∈ P.region := by
    filter_upwards [hh,(hv.mono_left generic_le_torus).eventually (L.isOpen.eventually_mem L.mem),
      generic_le_torus self_mem_nhdsWithin,generic_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with t h hq htor hb
    obtain ⟨P,hp,_,hU⟩ := V.full_subperiod_patch hs hΓ hl hf ht L hq
    refine ⟨P,hp,?_⟩
    have hc := ProjectiveModel.AnalyticSource.continuousAt (hg t hb htor)
    have h' := (N.eventually_point_iff (g t)
      (fun u => L.coord (V.chartPeriod hs hΓ (f (N.value u))) ∈ P.region)).mpr hU
    filter_upwards [hc.eventually h',h] with u hu he
    exact he ▸ hu
  exact hm.frequently.filter_mono generic_le_nhds
end
end ZilberPink.Coordinates.Variation
