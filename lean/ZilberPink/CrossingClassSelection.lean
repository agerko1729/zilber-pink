import ZilberPink.ADHCount
import ZilberPink.AlgebraicTransport

/-!
# Invariant bounded Hodge classes on punctured disks

The count stabilizes. In a fixed local marking, equal counts
force equality of the underlying finite sets of vectors, hence
the image of each invariant selection stabilizes as well.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Energy.Hermitian Energy.Hermitian.EndAngle
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r K d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (S : Set (V.BoundedClass K)) (h : ∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S)

private theorem preconnected_end {R : ℝ} (hR : 0 < R) : IsPreconnected (finiteEnd 0 R) := by
  have hg := finite_geometry 0 hR
  rw [← hg.cover]
  apply IsPreconnected.union'
  · obtain ⟨z,hz⟩ := (hg.simple (radial_lobe (s := 1) (.inl rfl))).nonempty
    exact ⟨z,lobe_subset (.inl rfl) hz⟩
  · exact (hg.simple (radial_sector (s := 1) (.inl rfl))).isPathConnected.isConnected.isPreconnected
  · exact (hg.simple (radial_sector (s := -1) (.inr rfl))).isPathConnected.isConnected.isPreconnected

include hw h in
private theorem selection_transfer {x y i : X} (hx : x ∈ V.patch i) (hy : y ∈ V.patch i)
    (he : boundedVectors V.label (V.Q i) (V.H i x) K ⊆ boundedVectors V.label (V.Q i) (V.H i y) K)
    (hm : x ∈ BoundedClass.x '' S) : y ∈ BoundedClass.x '' S := by
  rw [V.boundedVectors_eq_classes hw K hx,V.boundedVectors_eq_classes hw K hy] at he
  obtain ⟨p,hp,rfl⟩ := hm
  obtain ⟨q,hx',hi,hh⟩ := p.exists_rechart hx
  obtain ⟨q',hy,hj,hv⟩ := he ⟨q,hx',hi,rfl⟩
  exact ⟨q',h q q' (.inl ⟨hi.trans hj.symm,hv.symm⟩) (h p q hh hp),hy⟩

include hw hs h

theorem near_selection_iff_of_count (x : X) :
    M.Near x (fun y => V.classCount K y = V.classCount K x →
      (y ∈ BoundedClass.x '' S ↔ x ∈ BoundedClass.x '' S)) := by
  have hi := V.covers x
  refine (V.near_boundedVectors_subset hw hs K hi).mono fun y hy heq => ?_
  have hf := finite_boundedVectors (hw ▸ (V.polarized _ _ hi).mem_polarizedFrames) K
  rw [V.classCount_eq K hy.1,V.classCount_eq K hi] at heq
  have he := eq_of_subset_of_ncard_le hy.2 heq.ge hf
  exact ⟨V.selection_transfer hw S h hy.1 hi he.subset,V.selection_transfer hw S h hi hy.1 he.symm.subset⟩

theorem diskTest_selection : M.DiskTest (BoundedClass.x '' S) := by
  intro g hg hfreq
  obtain ⟨l,hl⟩ := V.eventually_classCount_disk hw K zero_lt_one hg
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hl)
  let D := finiteEnd 0 (min R 1)
  have hr : 0 < min R 1 := lt_min hR zero_lt_one
  have hd : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ D := by
    filter_upwards [eventually_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℂ) hr)] with t ht hz
    exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ht),by simpa only [Metric.mem_ball,dist_eq_norm] using hz⟩
  have hc (t : D) : V.classCount K (g t) = l := by
    have he : ‖t.val-0‖ < R := t.property.2.trans_le (min_le_left _ _)
    exact hR' (Metric.mem_ball.mpr (show dist t.val 0 < R by rw [dist_eq_norm];exact he)) (sub_ne_zero.mp (norm_pos_iff.mp t.property.1))
  haveI : PreconnectedSpace D := Subtype.preconnectedSpace (preconnected_end hr)
  have hloc : IsLocallyConstant (fun t : D => g t ∈ BoundedClass.x '' S) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have ht := (hg t.val ⟨t.property.1,t.property.2.trans_le (min_le_right _ _)⟩).continuousAt
    have ha : ∀ᶠ y in 𝓝 (M.point (g t)), V.classCount K (M.value y) = V.classCount K (g t) →
        (M.value y ∈ BoundedClass.x '' S ↔ g t ∈ BoundedClass.x '' S) :=
      (M.eventually_point_iff _ _).mpr (V.near_selection_iff_of_count hw hs S h (g t))
    filter_upwards [(continuous_subtype_val.tendsto t).eventually (ht.eventually ha)] with u hu
    exact propext (hu ((hc u).trans (hc t).symm))
  obtain ⟨t,ht,ht'⟩ := (hfreq.and_eventually hd).exists
  exact hd.mono fun u hu => (hloc.apply_eq_of_preconnectedSpace ⟨u,hu⟩ ⟨t,ht'⟩).mpr ht

end ZilberPink.Coordinates.Variation
