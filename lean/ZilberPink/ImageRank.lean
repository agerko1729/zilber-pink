import ZilberPink.ImageLift

/-!
# The period rank read directly in the marked image

Take the maximum over holomorphic germs of flags in the image.
No lift of these germs to the base is part of the hypothesis.
For a path connected base the answer is unchanged if the image
in one fiber is enlarged by any selection of rational translates.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {r : ℕ}

theorem flagGermRanks_mono (a : Fin r → ℤ) : Monotone (flagGermRanks a) := by
  rintro S T h k ⟨d, F, ha, hm, he⟩
  exact ⟨d, F, ha, hm.mono fun _ ht => h ht, he⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem rationalImage_rank_bound (Z : Subvariety X) :
    V.data.p Z ∈ upperBounds (flagGermRanks V.label (V.rationalImage Z)) := by
  rintro _ ⟨d, F, ha, hm, rfl⟩
  have hl := V.frequently_lift_rationalImage ha hm
  have hr := eventually_flagRank_le V.label ha hm.self_of_nhds.1
  have hf : ∀ᶠ t in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun s => F s i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  obtain ⟨t, ⟨g, i, e, hg, he⟩, ht, hF, hk⟩ := (hl.and_eventually (hm.and (hf.and hr))).exists
  obtain ⟨B, hb⟩ := V.transversality i d g hg (he.mono fun _ h => h.2.1)
  let C := fun s => F (t + s)
  have hC (i j) : AnalyticAt ℂ (fun s => C s i j) 0 :=
    (hF i j).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero t)
  have h₀ : (C 0).det ≠ 0 := by simpa only [C, add_zero] using ht.1
  have heq : flagKernel V.label B = flagKernel V.label C := by
    refine e.flagKernel_eq hb.analytic hb.flags.self_of_nhds.1 hC h₀ ?_
    filter_upwards [hb.flags, he] with s hs h p
    exact (congrArg (e.l.mulVec '' ·) (hs.2 p)).trans (h.2.2 p).symm
  have hB := V.flagRank_le_period (Z := Z) hg (he.mono fun _ h => h.1) he.self_of_nhds.2.1 hb
  rw [flagRank_eq_of_flagKernel_eq hb.flags.self_of_nhds.1 h₀ heq] at hB
  exact (Int.ofNat_le.mpr hk).trans hB

/-- If all points of the subvariety can be joined in the base
to the reference fiber, every intermediate collection of frames
gives the same largest germ rank. -/
theorem imageRank_isGreatest {Z : Subvariety X} {z : X}
    (hj : ∀ x ∈ (Z : Set X), Joined (M.point x) (M.point z)) {S : Set (Mat r)}
    (hS : V.periodImage Z z ⊆ S) (hT : S ⊆ V.rationalImage Z) :
    IsGreatest (flagGermRanks V.label S) (V.data.p Z) := by
  classical
  obtain ⟨i, g, B, hg, hy, hb, hk⟩ :=
    Nat.findGreatest_spec (Nat.zero_le (r * r)) (V.periodTest_zero Z.isIrreducible.1)
  have he : (flagRank V.label B : ℤ) = V.data.p Z :=
    congrArg (fun n : ℕ => (n : ℤ)) (flagRank_eq_dim hb.flags.self_of_nhds.1 hk)
  have hr := V.rank_mem_periodImage hg (hy.mono fun _ h => h.2) hy.self_of_nhds.1 hb
    (hj (g 0) hy.self_of_nhds.2).somePath
  exact ⟨he ▸ flagGermRanks_mono _ hS hr, fun _ h => V.rationalImage_rank_bound Z (flagGermRanks_mono _ hT h)⟩

/-- No smoothness or domination hypothesis on the subvariety. -/
theorem periodImage_isGreatest [PathConnectedSpace M.Points] (Z : Subvariety X) (z : X) :
    IsGreatest (flagGermRanks V.label (V.periodImage Z z)) (V.data.p Z) :=
  V.imageRank_isGreatest (fun _ _ => PathConnectedSpace.joined _ _) Subset.rfl V.periodImage_subset

end Variation
end ZilberPink.Coordinates
