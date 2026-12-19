import ZilberPink.PeriodReachLift

/-!
# The extended coordinates cannot exceed the generic period rank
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

theorem period_torus_rank (L : EmbeddingChart b k) {f : Vec d → X} {a : Vec d → Vec k}
    (hf : ∀ u ∈ Metric.ball 0 1, u ∈ torus d → M.AnalyticSource f u)
    (ht : Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) (𝓝[torus d] 0) (𝓝 b))
    (he : (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) =ᶠ[𝓝[torus d] 0] a) :
    ∃ᶠ u in 𝓝 0, ∃ P : ImagePatch k, P.rank = (V.data.p (whole X)).toNat ∧ ∀ᶠ v in 𝓝 u, a v ∈ P.region := by
  have hh := eventually_nhds_of_generic (he.filter_mono generic_le_torus)
  have hm : ∀ᶠ u in generic (0 : Vec d), ∃ P : ImagePatch k,
      P.rank = (V.data.p (whole X)).toNat ∧ ∀ᶠ v in 𝓝 u, a v ∈ P.region := by
    filter_upwards [hh,(ht.mono_left generic_le_torus).eventually (L.isOpen.eventually_mem L.mem),
      generic_le_torus self_mem_nhdsWithin,generic_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with t h hq htor hb
    obtain ⟨P,hp,_,hU⟩ := V.full_patch_of_attained hs hΓ hl L hq
    refine ⟨P,hp,?_⟩
    have hc := ProjectiveModel.AnalyticSource.continuousAt (hf t hb htor)
    have h' := (M.eventually_point_iff (f t)
      (fun u => L.coord (V.hodgePeriodMap hΓ hs u) ∈ P.region)).mpr hU
    filter_upwards [hc.eventually h',h] with u hu he
    exact he ▸ hu
  exact hm.frequently.filter_mono generic_le_nhds
end
end ZilberPink.Coordinates.Variation
