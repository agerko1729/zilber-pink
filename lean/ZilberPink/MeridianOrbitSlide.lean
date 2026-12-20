import ZilberPink.CharacterAction

/-! Slides translate a neighborhood of each puncture and fix a neighborhood of infinity. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open Cut PathCover

theorem sites (e : Change X Y) : e.map '' (X.P : Set ℂ) = Y.P := by
  have h := e.image
  change e.map '' (X.P : Set ℂ)ᶜ = (Y.P : Set ℂ)ᶜ at h
  rw [image_compl_eq e.map.bijective] at h
  exact compl_injective h

structure Slide (e : Change X Y) : Prop where
  near : ∀ p ∈ X.P, ∀ᶠ z in 𝓝 p, e.map z = z + (e.map p - p)
  far : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → e.map z = z

theorem slide_refl (X : Plane) : Slide (Change.refl X) :=
  ⟨fun p _ => Eventually.of_forall fun z => by simp [Change.refl],⟨0,fun _ _ => rfl⟩⟩

theorem Slide.trans {e : Change X Y} {f : Change Y Z} (he : Slide e) (hf : Slide f) : Slide (e.trans f) := by
  constructor
  · intro p hp
    have hm : e.map p ∈ (Y.P : Set ℂ) := (sites e) ▸ mem_image_of_mem e.map hp
    filter_upwards [he.near p hp,e.map.continuous.continuousAt.tendsto.eventually (hf.near _ hm)] with z hz ht
    change f.map (e.map z) = z + (f.map (e.map p) - p)
    rw [ht,hz]
    abel
  obtain ⟨R,hR⟩ := he.far
  obtain ⟨S,hS⟩ := hf.far
  refine ⟨max R S,fun z hz => ?_⟩
  change f.map (e.map z) = z
  rw [hR z (lt_of_le_of_lt (le_max_left _ _) hz),hS z (lt_of_le_of_lt (le_max_right _ _) hz)]

theorem Slide.symm {e : Change X Y} (he : Slide e) : Slide e.symm := by
  constructor
  · intro p hp
    have hm : e.map.symm p ∈ (X.P : Set ℂ) := (sites e.symm) ▸ mem_image_of_mem e.map.symm hp
    filter_upwards [e.map.symm.continuous.continuousAt.tendsto.eventually (he.near _ hm)] with z hz
    simp only [e.map.apply_symm_apply] at hz
    change e.map.symm z = z + (e.map.symm p - p)
    linear_combination -hz
  obtain ⟨R,hR⟩ := he.far
  exact ⟨R,fun z hz => e.map.injective ((e.map.apply_symm_apply z).trans (hR z hz).symm)⟩

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)

theorem nearby_slide (x : B) :
    ∀ᶠ y in 𝓝 x, ∀ h : y ∈ (D.chart x).patch,
      ∃ e : Change (D.X x) (D.X y), Slide e ∧ e.loops = ((D.chart x).e y h).loops := by
  obtain ⟨A⟩ := exists_motionBumps (D.marked_injective x)
  obtain ⟨S,hS,_,hb,_⟩ := uniform_motion_differential A.compact_disks (fun _ _ => A.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => A.outside t hz) A.at_center
  filter_upwards [(D.continuousAt_marked x).tendsto.eventually hS] with y hy h
  obtain ⟨g,hg,_⟩ := exists_diffeomorphism (A.smooth_plane (D.marked x y)) (hb _ hy)
  have hu (i) : g (D.sites x i) = D.branch x y i := by
    rw [hg]
    simpa only [Family.marked,D.center] using A.moves (D.marked x y) (some i)
  let e := Change.mk g (D.maps _ _ _ hu ((D.chart x).cover _ h))
    (show g (D.X x).w = (D.X y).w.val by rw [hg]; exact A.moves _ none)
  have he : e.Small := by
    change Differentiable ℝ g ∧ _
    refine ⟨by rw [hg];exact (A.smooth_plane _).differentiable one_ne_zero,fun z => ?_⟩
    change ‖fderiv ℝ g z - ContinuousLinearMap.id ℝ ℂ‖ ≤ _
    rw [hg]
    exact hb _ hy z
  refine ⟨e,⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := (D.cover x).symm ▸ (show p ∈ ((D.X x).P : Set ℂ) from hp)
    have ht : D.marked x x (some i) = D.sites x i := congrFun (D.center x) i
    filter_upwards [Metric.closedBall_mem_nhds (D.sites x i) (half_pos A.positive)] with z hz
    change g z = z + (g (D.sites x i) - D.sites x i)
    rw [hu,hg,←ht]
    exact A.inside _ (some i) (ht.symm ▸ hz)
  · obtain ⟨R,hR⟩ := A.compact_disks.isBounded.subset_closedBall (0:ℂ)
    refine ⟨R,fun z hz => ?_⟩
    change g z = z
    rw [hg]
    exact A.outside _ fun h' => hz.not_ge (mem_closedBall_zero_iff.mp (hR h'))
  apply Change.loops_eq_of_small he ((D.chart x).isSmall _ h)
  intro z hz
  rw [←D.cover] at hz
  obtain ⟨i,rfl⟩ := hz
  exact (hu i).trans ((D.chart x).values _ _ _).symm

end
end ZilberPink.MeridianOrbit
