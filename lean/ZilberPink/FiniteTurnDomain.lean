import ZilberPink.FiniteTurnMark
import ZilberPink.CrossingEscape

/-!
# Membership in the maximal domain of limit periods

The coordinate turns through a given point test whether
a partial extension is defined there. A partial extension
must have closed preimages of compact sets.
-/

namespace ZilberPink.Coordinates.Variation.PartialPeriodExtension

open Set Filter ComplexGerms ProjectiveModel PuncturedCube
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} [IrreducibleSpace U] {ho : IsOpen U} {V : Variation (M.restrictOpen ho) r}
    {hs : (M.restrictOpen ho).Smooth} {z : U} {Γ : Subgroup (RationalChange r)}
    {hΓ : V.monodromyGroup z ≤ Γ} (E : V.PartialPeriodExtension hs hΓ) (hl : V.DomainLevel hs z Γ)
    {g : Vec d → X} (hg : MapsTo g (region d) U) (h : Holomorphic (M.restrictOpen ho) (openValue U ∘ g))

include hl hg in
theorem mem_iff_finiteTurns (hc : ContinuousAt (M.point ∘ g) 0) :
    M.point (g 0) ∈ E.B ↔ V.FiniteTurns h := by
  letI := V.locallyCompactSpace_domain hs hΓ hl
  have hden : (0 : Vec d) ∈ closure (region d) := mem_closure_iff_nhds.mpr fun _ hS =>
    nonempty_of_mem (inter_mem (generic_le_nhds hS) generic_region)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hden
  let q := V.openPeriods hs hΓ ∘ M.point ∘ g
  have ha : (E.g ∘ M.point ∘ g) =ᶠ[𝓝[region d] 0] q :=
    eventually_mem_nhdsWithin.mono fun _ ht => E.agrees (hg ht)
  constructor
  · intro hx
    have ht : Tendsto q (𝓝[region d] 0) (𝓝 (E.g (M.point (g 0)))) :=
      ((E.continuous _ hx).comp_of_eq hc rfl).continuousWithinAt.congr' ha
    exact V.finiteTurns_of_cluster_hodgePeriod h hΓ hs hl ht.mapClusterPt
  intro hh
  obtain ⟨b,hb⟩ := V.period_limit_of_finiteTurns hs hΓ hl h hh (A := region d)
    (Eventually.of_forall fun t ht => h.continuousOn.continuousAt (isOpen_region.mem_nhds ht))
  change Tendsto q (𝓝[region d] 0) (𝓝 b) at hb
  obtain ⟨K,hK,_,hk⟩ := LocallyCompactSpace.local_compact_nhds b _ univ_mem
  have hm : ∀ᶠ t in 𝓝[region d] 0, M.point (g t) ∈ E.B ∩ E.g ⁻¹' K := by
    filter_upwards [eventually_mem_nhdsWithin,hb.eventually hK,ha] with t ht hu he
    exact ⟨E.subset (hg ht),show (E.g ∘ M.point ∘ g) t ∈ K from he.symm ▸ hu⟩
  exact ((E.closed K hk).mem_of_tendsto hc.continuousWithinAt hm).1

include hl hg in
theorem mem_iff_face_turns {p : Vec d} (hp : ‖p‖ < 1) (hc : ContinuousAt (M.point ∘ g) p) :
    M.point (g p) ∈ E.B ↔ ∀ i, p i = 0 → IsOfFinOrder (V.turnAt h i) := by
  have ht : MapsTo (g ∘ face p) (region d) U := hg.comp (mapsTo_face hp)
  have ha : ContinuousAt (M.point ∘ (g ∘ face p)) 0 :=
    hc.comp_of_eq (analyticAt_face p 0).continuousAt (face_zero p)
  have he := E.mem_iff_finiteTurns hl ht (h.on_face hp) ha
  rw [← V.finiteTurns_on_face h hp]
  simpa only [Function.comp_apply,face_zero] using he

end ZilberPink.Coordinates.Variation.PartialPeriodExtension
