import ZilberPink.PeriodReachRank

/-!
# Compact patches of the period-image closure at limits of attained values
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

theorem period_patch_of_ultra (L : EmbeddingChart b k) {F : Ultrafilter (Vec k)}
    (hF : (F : Filter _) ≤ 𝓝 (L.coord b))
    (hS : L.coord '' (range (V.hodgePeriodMap hΓ hs) ∩ L.region) ∈ F) :
    ∃ P : ImagePatch k, P.rank ≤ (V.data.p (whole X)).toNat ∧
      P.region ⊆ L.coord '' (closure (range (V.hodgePeriodMap hΓ hs)) ∩ L.region) ∧ P.core ∈ F := by
  letI := V.t2Space_domain hs hΓ hl
  letI := V.locallyCompactSpace_domain hs hΓ hl
  obtain ⟨G,ht,hG⟩ := V.lift_period_ultra hs hΓ L hF hS
  obtain ⟨d,f,hg,hf⟩ := M.exists_torus_lift G
  have h := V.period_torus_limit hs hΓ hl hf hg ht
  obtain ⟨a,ha,_,he⟩ := V.period_torus_coord hs hΓ hl L hf h
  have hm : (F : Filter _) ≤ Filter.map a (𝓝 0) := by
    rw [← hG]
    refine (map_mono hg).trans ?_
    rw [Filter.map_map]
    change Filter.map (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point ∘ f) _ ≤ _
    rw [Filter.map_congr he]
    exact map_mono nhdsWithin_le_nhds
  have hA : ∀ᶠ t in 𝓝[torus d] 0, V.hodgePeriodMap hΓ hs (M.point (f t)) ∈ range (V.hodgePeriodMap hΓ hs) :=
    Eventually.of_forall fun t => mem_range_self _
  exact ImagePatch.of_lift ha hm (L.extend_coord h hA ha he) (V.period_torus_rank hs hΓ hl L hf h he)
end
end ZilberPink.Coordinates.Variation
