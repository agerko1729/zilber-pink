import ZilberPink.ACKAssembly

/-!
# A finite family of punctured disks covering a curve

For the global covering property only the
punctured closed disks of radius one half
are needed. The maps are holomorphic on
the larger punctured open disks.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Filter Set Metric Energy.Hermitian LinePatches
open scoped Topology

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
    {P : Finset ℂ} (G : N.CurveProjection P)

def halfDisk : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ ≤ 1/2}

theorem halfDisk_subset : halfDisk ⊆ finiteEnd 0 1 := by
  intro z hz
  change 0 < ‖z-0‖ ∧ ‖z-0‖ < 1
  rw [sub_zero]
  exact ⟨norm_pos_iff.mpr hz.1,hz.2.trans_lt (by norm_num)⟩

private theorem local_disks (x : Para) : ∃ S : Finset (ℂ → T),
    (∀ g ∈ S, ∀ t ∈ finiteEnd 0 1, N.HolomorphicCurveAt g t) ∧
    ∀ᶠ u in 𝓝 x, ∀ y : T, AffineLine.coord (G.f y) = coordinate u.1 u.2.val →
      ∃ g ∈ S, y ∈ g '' halfDisk := by
  classical
  obtain ⟨I,hI,F,hF,he⟩ := G.exists_branches (coordinate_generic P x.1 x.2.val)
  letI := hI
  letI := Fintype.ofFinite I
  let Z := (G.finite_fiber (coordinate x.1 x.2.val)).toFinset
  let C := fun (y : T) (_ : ℂ) => y
  let S := Finset.univ.image F ∪ Z.image C
  refine ⟨S,?_,?_⟩
  · intro g hg t ht
    rcases Finset.mem_union.mp hg with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hF i _ ht
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨G.j,.of_forall fun _ => G.coord_ne y,show AnalyticAt ℂ (fun _ => N.chart G.j y) t from analyticAt_const⟩
  have hW : halfDisk ∈ 𝓝[≠] (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 (by norm_num : (0:ℝ)<1/2))] with z hz hu
    exact ⟨hz,by simpa using hu⟩
  have hh : ∀ᶠ u in 𝓝 x, u.1 = x.1 := (continuous_fst.tendsto x).eventually (show ∀ᶠ j in 𝓝 x.1, j = x.1 by simp)
  have hq : Continuous (fun u : Para => u.2.val) := continuous_subtype_val.comp continuous_snd
  filter_upwards [hh,(hq.tendsto x).eventually (eventually_nhdsWithin_iff.mp (he _ hW))] with u hh ht y hy
  rw [hh] at hy
  by_cases h : u.2.val = x.2.val
  · rw [h] at hy
    have hy' : y ∈ Z := (G.finite_fiber _).mem_toFinset.mpr hy
    obtain ⟨t,ht⟩ := (show ∀ᶠ t in 𝓝[≠] (0:ℂ), t ∈ halfDisk from hW).exists
    exact ⟨C y,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy'),t,ht,rfl⟩
  obtain ⟨i,u,hu,he⟩ := ht h y hy
  exact ⟨F i,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),u,hu,he⟩

include G in
theorem finite_disk_cover : ∃ S : Finset (ℂ → T),
    (∀ g ∈ S, ∀ t ∈ finiteEnd 0 1, N.HolomorphicCurveAt g t) ∧ ∀ y : T, ∃ g ∈ S, y ∈ g '' halfDisk := by
  classical
  choose S hs he using G.local_disks
  let W := fun x : Para => {u : Para | ∀ y : T, AffineLine.coord (G.f y) = coordinate u.1 u.2.val →
    ∃ g ∈ S x, y ∈ g '' halfDisk}
  obtain ⟨F,_,hf⟩ := isCompact_univ.elim_nhds_subcover W fun t _ => he t
  refine ⟨F.biUnion S,fun g hg => ?_,fun y => ?_⟩
  · obtain ⟨x,_,hg⟩ := Finset.mem_biUnion.mp hg
    exact hs x g hg
  obtain ⟨x,hx⟩ := parameter_surjective (AffineLine.coord (G.f y))
  obtain ⟨u,hu,hw⟩ := mem_iUnion₂.mp (hf (mem_univ x))
  obtain ⟨g,hg,hy⟩ := hw y hx.symm
  exact ⟨g,Finset.mem_biUnion.mpr ⟨u,hu,hg⟩,hy⟩

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
