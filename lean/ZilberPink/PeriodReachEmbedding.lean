import ZilberPink.PeriodReachRemovable
import ZilberPink.EmbeddingChart
import ZilberPink.ArcResolutionFill

/-!
# Extending through walls within a chosen quotient embedding
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DomainQuotient.EmbeddingChart
open ArcResolution
variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
  {b : DomainQuotient Γ D} (L : EmbeddingChart b k) {A : Set (DomainQuotient Γ D)}

theorem image_closure_sub : L.coord '' (closure A ∩ L.region) ⊆ closure (L.coord '' (A ∩ L.region)) := by
  rintro _ ⟨t,⟨ht,hu⟩,rfl⟩
  apply isClosed_closure.mem_of_frequently_of_tendsto _ (L.continuous t hu).tendsto
  exact ((mem_closure_iff_frequently.mp ht).and_eventually (L.isOpen.eventually_mem hu)).mono
    fun y hy => subset_closure ⟨y,hy,rfl⟩

theorem extend_coord [LocallyCompactSpace (DomainQuotient Γ D)] [T2Space (DomainQuotient Γ D)]
    {q : Vec d → DomainQuotient Γ D} {f : Vec d → Vec k}
    (ht : Tendsto q (𝓝[torus d] 0) (𝓝 b)) (hq : ∀ᶠ u in 𝓝[torus d] 0, q u ∈ A)
    (hf : AnalyticAt ℂ f 0) (he : (L.coord ∘ q) =ᶠ[𝓝[torus d] 0] f) :
    ∀ᶠ u in 𝓝 0, f u ∈ L.coord '' (closure A ∩ L.region) := by
  obtain ⟨K,hK,hb,hm⟩ := exists_compact_subset L.isOpen L.mem
  have hk := hK.inter_right (isClosed_closure (s := A))
  have hc : IsClosed (L.coord '' (K ∩ closure A)) :=
    (hk.image_of_continuousOn (fun t hy => (L.continuous t (hm hy.1)).continuousWithinAt)).isClosed
  have hd : ∀ᶠ u in 𝓝[torus d] 0, f u ∈ L.coord '' (K ∩ closure A) := by
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hb),he,hq] with u hu he hv
    exact ⟨q u,⟨hu,subset_closure hv⟩,he⟩
  have ho := extend_torus hf hd
  rw [hc.closure_eq] at ho
  exact ho.mono (fun _ h => image_mono (show K ∩ closure A ⊆ closure A ∩ L.region from fun _ ht => ⟨ht.2,hm ht.1⟩) h)

end DomainQuotient.EmbeddingChart
end
end ZilberPink.Coordinates
