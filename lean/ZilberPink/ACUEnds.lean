import ZilberPink.ACKOmitted

/-!
# The compact and escaping parts of a finite family of ends

For a family of punctured disks whose cluster values are limits,
only the escaping disks can contribute outside compact sets.
All statements about germs use the full neighborhood of a
noncentral disk parameter.
-/

namespace ZilberPink.PeriodEnds

open Filter Set Metric Energy.Hermitian Coordinates.ProjectiveModel.CurveProjection
open scoped Topology

variable {Y I : Type} [TopologicalSpace Y] [T2Space Y] [Finite I]

def Escapes (q : ℂ → Y) : Prop :=
  ∀ b, ¬ MapClusterPt b (𝓝[≠] (0 : ℂ)) q

omit [T2Space Y] in
theorem Escapes.avoids {q : ℂ → Y} (h : Escapes q) {K : Set Y} (hk : IsCompact K) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), q t ∉ K := by
  by_contra! hh
  obtain ⟨b,_,hb⟩ := hk.exists_mapClusterPt_of_frequently hh
  exact h b hb

def Varies (q : ℂ → Y) (t : ℂ) : Prop :=
  ∃ᶠ s in 𝓝 t, q s ≠ q t

structure EndFamily (S : Set Y) (q : I → ℂ → Y) : Prop where
  continuous : ∀ i t, t ∈ halfDisk → ContinuousAt (q i) t
  cluster : ∀ i b, MapClusterPt b (𝓝[≠] (0 : ℂ)) (q i) → ContinuousAt (Function.update (q i) 0 b) 0
  covers : S = closure (⋃ i, q i '' halfDisk)
  lands : ∀ i t, t ∈ halfDisk → ∀ᶠ s in 𝓝 t, q i s ∈ S

namespace EndFamily

variable {q : I → ℂ → Y} {S : Set Y} (h : EndFamily S q)
include h

omit [Finite I] in
theorem compact_of_cluster {i : I} (hi : ¬ Escapes (q i)) : IsCompact (closure (q i '' halfDisk)) := by
  classical
  unfold Escapes at hi
  push Not at hi
  obtain ⟨b,hb⟩ := hi
  let f := Function.update (q i) 0 b
  let K := closedBall (0 : ℂ) (1/2)
  have hc : ContinuousOn f K := by
    intro t ht
    by_cases h₀ : t = 0
    · subst t
      exact (h.cluster i b hb).continuousWithinAt
    have he : f =ᶠ[𝓝 t] q i := (eventually_ne_nhds h₀).mono fun x hx => Function.update_of_ne hx ..
    exact ((h.continuous i t ⟨h₀,mem_closedBall_zero_iff.mp ht⟩).congr_of_eventuallyEq he).continuousWithinAt
  have hk := (isCompact_closedBall _ _).image_of_continuousOn hc
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro y ⟨t,ht,rfl⟩
  exact ⟨t,mem_closedBall_zero_iff.mpr ht.2,Function.update_of_ne ht.1 ..⟩

omit [Finite I] [T2Space Y] in
theorem compact_truncation (i : I) {U : Set ℂ} (hU : U ∈ 𝓝[≠] (0 : ℂ)) :
    ∃ K : Set Y, IsCompact K ∧ ∀ t ∈ halfDisk, q i t ∉ K → t ∈ U := by
  obtain ⟨A,hA,ho,h₀⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hU)
  let L := closedBall (0 : ℂ) (1/2) \ A
  have hL : IsCompact L := (isCompact_closedBall _ _).diff ho
  have hs : L ⊆ halfDisk := fun t ht => ⟨fun e => ht.2 (e.symm ▸ h₀), mem_closedBall_zero_iff.mp ht.1⟩
  refine ⟨q i '' L,hL.image_of_continuousOn (fun t ht => (h.continuous i t (hs ht)).continuousWithinAt),?_⟩
  intro t ht hn
  apply hA _ ht.1
  by_contra hc
  exact hn ⟨t,⟨mem_closedBall_zero_iff.mpr ht.2,hc⟩,rfl⟩

theorem exists_compact {U : Set ℂ} (hU : U ∈ 𝓝[≠] (0 : ℂ)) :
    ∃ K : Set Y, IsCompact K ∧
      (∀ i, ¬ Escapes (q i) → closure (q i '' halfDisk) ⊆ K) ∧
      ∀ i t, t ∈ halfDisk → q i t ∉ K → t ∈ U := by
  classical
  have hex (i) : ∃ K : Set Y, IsCompact K ∧
      (¬ Escapes (q i) → closure (q i '' halfDisk) ⊆ K) ∧
      ∀ t ∈ halfDisk, q i t ∉ K → t ∈ U := by
    by_cases hi : Escapes (q i)
    · obtain ⟨K,hK,hT⟩ := h.compact_truncation i hU
      exact ⟨K,hK,fun hh => (hh hi).elim,hT⟩
    exact ⟨_,h.compact_of_cluster hi,fun _ => Subset.rfl,fun t ht hn => (hn (subset_closure ⟨t,ht,rfl⟩)).elim⟩
  choose K hK hcov hT using hex
  exact ⟨⋃ i, K i,isCompact_iUnion hK,fun i hi => (hcov i hi).trans (subset_iUnion K i),
    fun i t ht hn => hT i t ht (fun hh => hn (mem_iUnion_of_mem i hh))⟩

end EndFamily
end ZilberPink.PeriodEnds
