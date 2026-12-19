import ZilberPink.AABMotion

/-!
# Following a finite moving configuration

Clipping the parameter to a small closed interval extends
a local plane motion over all times.
-/

namespace ZilberPink.PathCover.PlaneMotion

open Set Filter Function Energy.Cut unitInterval
open scoped Topology

variable {J : Type*} [Fintype J] {q : I → J → ℂ} {a : I}

theorem exists_near (hq : ∀ᶠ t in 𝓝 a, ContinuousAt q t) (h : Injective (q a)) :
    ∃ E : PlaneMotion, ∀ᶠ t in 𝓝 a, ∀ j, E.map t (q a j) = q t j := by
  obtain ⟨B⟩ := exists_motionBumps h
  obtain ⟨e,he⟩ := B.exists_smooth_motions
  obtain ⟨b,c,ha,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds (hq.and (hq.self_of_nhds.eventually he))
  let r := fun s : I => max b (min c s)
  have hr (s : I) : r s ∈ Icc b c := ⟨le_max_left _ _,max_le (ha.1.trans ha.2) (min_le_left _ _)⟩
  have hc : Continuous (q ∘ r) :=
    continuous_iff_continuousAt.mpr fun t => ((hs (hr t)).1).comp
      (continuous_const.max (continuous_const.min continuous_id)).continuousAt
  let u := fun t => e (q (r t))
  have hu (t : I) (z : ℂ) : u t z = B.motion (q (r t)) z := congrFun (hs (hr t)).2.1 z
  have hcont : Continuous (fun p : I × ℂ => u p.1 p.2) := by
    simp_rw [hu]
    exact B.smooth.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  let E : PlaneMotion := ⟨u,hcont,B.disks,B.compact_disks,fun t z hz => (hu t z).trans (B.outside _ hz)⟩
  refine ⟨E,?_⟩
  filter_upwards [hn] with t ht j
  have ht' : r t = t := by simp only [r,min_eq_right ht.2,max_eq_right ht.1]
  exact (hu t _).trans (by rw [ht',B.moves])

end ZilberPink.PathCover.PlaneMotion
