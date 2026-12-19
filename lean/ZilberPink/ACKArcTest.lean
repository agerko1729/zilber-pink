import ZilberPink.ACKBranches
import ZilberPink.ACIEscape
import ZilberPink.EmbeddingChart

/-!
# Period arcs in quotient coordinates

A punctured curve either gives a holomorphic arc
through the chosen value or avoids that value's
neighborhood near the puncture.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Energy.Hermitian DomainQuotient
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T]
    {n d m k : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M d)
    (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)} (hΓ : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel hs x Γ) {f : T → X} (hf : N.RegularInCharts M f)
    {b : DomainQuotient Γ (V.hodgeDomain x)} (L : EmbeddingChart b k)

include hl hf in
theorem period_arcTest :
    let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
    ProjectiveModel.CurveProjection.ArcTest N (L.coord ∘ q) (q ⁻¹' L.region) (L.coord b) := by
  let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
  change ProjectiveModel.CurveProjection.ArcTest N (L.coord ∘ q) (q ⁻¹' L.region) (L.coord b)
  intro F hF
  by_cases hc : MapClusterPt b (𝓝[≠] (0 : ℂ)) (q ∘ F)
  · have hu := V.hodgePeriod_extension_of_cluster hs hΓ hl zero_lt_one (fun z hz => hf.holomorphicCurveAt (hF z hz)) hc
    let g := Function.update (q ∘ F) 0 b
    have h₀ : g 0 = b := Function.update_self ..
    have ht : Tendsto g (𝓝 0) (𝓝 b) := h₀ ▸ hu.1.tendsto
    have ha : AnalyticAt ℂ (L.coord ∘ g) 0 := analyticAt_pi_iff.mpr fun i =>
      hu.2 univ (.of_forall fun _ => mem_univ _) _ ((L.holomorphic b L.mem).component i)
    refine ⟨L.coord ∘ g,ha,congrArg L.coord h₀,?_,?_⟩
    · filter_upwards [ht.eventually (L.isOpen.mem_nhds L.mem)] with t ht
      by_cases hn : t = 0
      · exact Or.inl (congrArg L.coord (hn ▸ h₀))
      have he : g t = q (F t) := Function.update_of_ne hn ..
      exact Or.inr ⟨F t,show q (F t) ∈ L.region from he ▸ ht,congrArg L.coord he.symm⟩
    exact .of_forall fun t hn _ he => (congrArg L.coord (Function.update_of_ne hn ..)).trans he
  rw [mapClusterPt_iff_frequently] at hc
  push Not at hc
  obtain ⟨U,hU,hg⟩ := hc
  have hh : ∀ᶠ y in 𝓝 (L.coord b), y ∈ L.coord '' L.region → L.recover y ∈ U := by
    apply eventually_nhdsWithin_iff.mp
    have h := L.continuous_recover _ (mem_image_of_mem _ L.mem)
    rw [ContinuousWithinAt,L.left_inv _ L.mem] at h
    exact h.eventually hU
  refine ⟨fun _ => L.coord b,analyticAt_const,rfl,.of_forall fun _ => mem_insert _ _,?_⟩
  filter_upwards [(continuous_fst.tendsto ((0:ℂ),L.coord b)).eventually (eventually_nhdsWithin_iff.mp hg),
    (continuous_snd.tendsto ((0:ℂ),L.coord b)).eventually hh] with t ht hh hn hm he
  have hx := hh ⟨q (F t.1),hm,he⟩
  change L.coord (q (F t.1)) = t.2 at he
  rw [← he,L.left_inv _ hm] at hx
  exact (ht hn hx).elim

end ZilberPink.Coordinates.Variation
