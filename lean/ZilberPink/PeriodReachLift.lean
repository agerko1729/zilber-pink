import ZilberPink.PeriodReachCoord
import ZilberPink.PeriodReachEmbedding

/-!
# From nearby attained coordinates to an approach on the base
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

omit hl in
theorem lift_period_ultra (L : EmbeddingChart b k) {F : Ultrafilter (Vec k)}
    (hF : (F : Filter _) ≤ 𝓝 (L.coord b))
    (hS : L.coord '' (range (V.hodgePeriodMap hΓ hs) ∩ L.region) ∈ F) :
    ∃ G : Ultrafilter X, Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point) (G : Filter _) (𝓝 b) ∧
      Filter.map (L.coord ∘ V.hodgePeriodMap hΓ hs ∘ M.point) (G : Filter _) = F := by
  let p := V.hodgePeriodMap hΓ hs ∘ M.point
  have hU : (L.coord ∘ p) '' (p ⁻¹' L.region) ∈ F := by
    apply mem_of_superset hS
    rintro _ ⟨_,⟨⟨x,rfl⟩,hx⟩,rfl⟩
    exact ⟨M.value x,hx,rfl⟩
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
end
end ZilberPink.Coordinates.Variation
