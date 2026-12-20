import ZilberPink.MeridianOrbitCircuit

/-! Moving labeled punctures by translations while keeping finitely many paths fixed. -/

namespace ZilberPink.ScottMotion

open Set Function Filter Metric Energy.Cut PathCover Energy.Characters
open scoped Topology
noncomputable section

variable {l : ℕ} {K : Set ℂ} {u : Fin l → ℂ}

private theorem translations (hi : Injective u) (hk : IsClosed K) (hu : ∀ i, u i ∉ K) :
    ∀ᶠ v in 𝓝 u, ∃ f : ℂ ≃ₜ ℂ, (∀ i, f (u i) = v i) ∧ (∀ z ∈ K, f z = z) ∧
      (∀ i, ∀ᶠ z in 𝓝 (u i), f z = z + (f (u i) - u i)) ∧ (∃ R : ℝ, ∀ z, R < ‖z‖ → f z = z) := by
  obtain ⟨C⟩ := exists_motionBumps hi
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, closedBall (u i) t ⊆ Kᶜ := eventually_all.mpr fun i => by
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hk.isOpen_compl.mem_nhds (hu i))
    filter_upwards [eventually_lt_nhds hr] with t ht
    exact (closedBall_subset_ball ht).trans h
  obtain ⟨t,ht,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds C.positive).and ht).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  let B : MotionBumps u := ⟨t,ht,fun i j h => by linarith only [h₁,C.apart i j h]⟩
  have hd : B.disks ⊆ Kᶜ := iUnion_subset h₂
  obtain ⟨S,hS,_,h,_⟩ := uniform_motion_differential B.compact_disks (fun _ _ => B.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => B.outside t hz) B.at_center
  filter_upwards [hS] with v hv
  obtain ⟨f,hf,_⟩ := exists_diffeomorphism (B.smooth_plane _) (h _ hv)
  refine ⟨f,fun i => by rw [hf,B.moves],fun z hz => by rw [hf,B.outside _ (fun he => hd he hz)],?_⟩
  constructor
  · intro i
    filter_upwards [closedBall_mem_nhds (u i) (half_pos ht)] with z hz
    rw [hf,B.moves]
    exact B.inside v i hz
  obtain ⟨R,hR⟩ := B.compact_disks.isBounded.subset_closedBall (0:ℂ)
  exact ⟨R,fun z hz => by rw [hf,B.outside _ fun h' => hz.not_ge (mem_closedBall_zero_iff.mp (hR h'))]⟩

theorem slide_loops {P : Finset ℂ} (hi : Injective u) (he : Finset.univ.image u = P)
    (x : punctured P) (S : Set (Path x x)) (hs : S.Finite) :
    ∀ᶠ v in 𝓝 u, ∃ (y : punctured (Finset.univ.image v)) (e : Change ⟨P,x⟩ ⟨Finset.univ.image v,y⟩),
      MeridianOrbit.Slide e ∧ (∀ i, e.map (u i) = v i) ∧ x.val = y.val ∧ ∀ γ ∈ S, ∀ t, (e.onPath γ t).val = (γ t).val := by
  let K := {x.val} ∪ ⋃ γ ∈ S, Set.range (fun t => (γ t).val)
  have hc : IsClosed K := isClosed_singleton.union (hs.isClosed_biUnion fun γ _ =>
    (isCompact_range (continuous_subtype_val.comp γ.continuous)).isClosed)
  have hK : K ⊆ punctured P := by
    refine union_subset (singleton_subset_iff.mpr x.property) (iUnion₂_subset fun γ _ => ?_)
    rintro _ ⟨t,rfl⟩
    exact (γ t).property
  have hq : ∀ i, u i ∉ K := fun i h => hK h (by rw [← he];exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  filter_upwards [translations hi hc hq] with v hv
  obtain ⟨f,hf,hfix,hnear,hfar⟩ := hv
  have hfix₀ : f x.val = x.val := hfix _ (Or.inl rfl)
  have him : f '' punctured P = punctured (Finset.univ.image v) := by
    rw [punctured,punctured,image_compl_eq f.bijective,← he,Finset.coe_image,Finset.coe_image,
      ← image_comp,show f ∘ u = v from funext hf]
  let y : punctured (Finset.univ.image v) := ⟨f x.val,him ▸ mem_image_of_mem f x.property⟩
  let e : Change ⟨P,x⟩ ⟨Finset.univ.image v,y⟩ := ⟨f,him,rfl⟩
  refine ⟨y,e,⟨?_,hfar⟩,hf,hfix₀.symm,fun γ hγ t => ?_⟩
  · intro p hp
    change p ∈ P at hp
    rw [←he] at hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hnear i
  exact hfix _ (Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,mem_range_self t⟩))

end
end ZilberPink.ScottMotion
