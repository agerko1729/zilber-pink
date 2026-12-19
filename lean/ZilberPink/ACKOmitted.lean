import ZilberPink.ACKGlobal
import ZilberPink.ACIEscape

/-!
# Only finitely many period values are added

A punctured disk of the finite covering contributes
at most one new value, namely its possible limit
at the puncture.
-/

namespace ZilberPink.Coordinates

open Filter Set Metric ProjectiveModel.CurveProjection
open scoped Topology

namespace ProjectiveModel.CurveProjection

theorem cluster_of_omitted {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : ℂ → Y}
    (hc : ContinuousOn f halfDisk) {b : Y} (hb : b ∈ closure (f '' halfDisk)) (hn : b ∉ f '' halfDisk) :
    MapClusterPt b (𝓝[≠] (0:ℂ)) f := by
  rw [mapClusterPt_iff_frequently]
  intro U hU
  by_contra! hh
  obtain ⟨A,hA,ho,h₀⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
  let K := closedBall (0:ℂ) (1/2) \ A
  have hK : IsCompact K := (isCompact_closedBall _ _).diff ho
  have hsub : K ⊆ halfDisk := fun z hz => ⟨fun h => hz.2 (h.symm ▸ h₀), by simpa using hz.1⟩
  have hv : (f '' K)ᶜ ∈ 𝓝 b := (hK.image_of_continuousOn (hc.mono hsub)).isClosed.isOpen_compl.mem_nhds
    (fun h => hn (image_mono hsub h))
  obtain ⟨_,⟨hu,hv⟩,z,hz,rfl⟩ := mem_closure_iff_nhds.mp hb _ (inter_mem hU hv)
  exact hv ⟨z,⟨by simpa using hz.2,fun h => hA h hz.1 hu⟩,rfl⟩

end ProjectiveModel.CurveProjection

namespace Variation

open Energy.Hermitian DomainQuotient

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T]
    {n d m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} (V : Variation M d)
    (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)} (hΓ : V.monodromyGroup x ≤ Γ)
    (hl : V.DomainLevel hs x Γ) {P : Finset ℂ} (G : N.CurveProjection P)
    {f : T → X} (hf : N.RegularInCharts M f)

include hl in
theorem subsingleton_disk_omitted {g : ℂ → X} (hg : ∀ t ∈ finiteEnd 0 1, M.HolomorphicCurveAt g t) :
    let S := (V.hodgePeriodMap hΓ hs ∘ M.point ∘ g) '' halfDisk
    (closure S \ S).Subsingleton := by
  letI := V.t2Space_domain hs hΓ hl
  let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ g
  have hc : ContinuousOn q halfDisk := fun z hz =>
    ((V.continuous_hodgePeriodMap hΓ hs).continuousAt.comp (hg z (halfDisk_subset hz)).continuousAt).continuousWithinAt
  have hh (b) (hb : b ∈ closure (q '' halfDisk) \ q '' halfDisk) : Tendsto q (𝓝[≠] (0:ℂ)) (𝓝 b) := by
    have hv := (V.hodgePeriod_extension_of_cluster hs hΓ hl zero_lt_one hg (cluster_of_omitted hc hb.1 hb.2)).1
    have ht := hv.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0)
    rw [Function.update_self] at ht
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun _ hn => Function.update_of_ne hn ..)
  exact fun _ hb _ hb' => tendsto_nhds_unique (hh _ hb) (hh _ hb')

include hl G hf in
theorem finite_curve_omitted :
    let S := range (V.hodgePeriodMap hΓ hs ∘ M.point ∘ f)
    (closure S \ S).Finite := by
  obtain ⟨F,hF,he⟩ := G.finite_disk_cover
  let q := V.hodgePeriodMap hΓ hs ∘ M.point ∘ f
  let S := fun g : ↥F => (q ∘ g.val) '' halfDisk
  have hh : range q = ⋃ g, S g := by
    ext b
    rw [mem_iUnion]
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨g,hg,z,hz,rfl⟩ := he t
      exact ⟨⟨g,hg⟩,z,hz,rfl⟩
    rintro ⟨g,z,_,rfl⟩
    exact ⟨g.val z,rfl⟩
  have ht (g : ↥F) : (closure (S g) \ S g).Finite :=
    (V.subsingleton_disk_omitted hs hΓ hl (fun t ht => hf.holomorphicCurveAt (hF _ g.property t ht))).finite
  change (closure (range q) \ range q).Finite
  rw [hh]
  have hsub : closure (⋃ g, S g) ⊆ ⋃ g, closure (S g) :=
    closure_minimal (iUnion_mono fun _ => subset_closure) (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  refine (finite_iUnion ht).subset fun b hb => ?_
  obtain ⟨g,hg⟩ := mem_iUnion.mp (hsub hb.1)
  exact mem_iUnion.mpr ⟨g,hg,fun h => hb.2 (mem_iUnion_of_mem g h)⟩

end Variation
end ZilberPink.Coordinates
