import ZilberPink.BoundedVectors
import ZilberPink.ClassAlgebraicity
import ZilberPink.CountStrata

/-!
# Bounded components from upper level sets of the fiber count

In a fixed marking, the bounded classes near a point come
from the finite list at that point. Equal counts force
equality of the lists and of membership in the image of
any selection invariant under class steps. Thus it suffices
to prove algebraicity for the upper level sets of the count.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r K d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x i : X}

/-- Number of bounded lattice Hodge classes in the fiber,
in weight zero. Different markings give the same count. -/
noncomputable def classCount (K : ℕ) (x : X) : ℕ :=
  (boundedVectors V.label (V.Q x) (V.H x x) K).ncard

theorem classCount_eq (K : ℕ) (hi : x ∈ V.patch i) :
    V.classCount K x = (boundedVectors V.label (V.Q i) (V.H i x) K).ncard := by
  have hx := V.covers x
  exact boundedVectors_ncard (e := V.transition hi hx)
    ⟨V.transition_integral hi hx, V.isometry _ _ _ hi hx, V.transition_step hi hx⟩ K

/-- The count concerns distinct vectors, regardless of the
number of patches in which the classes are represented. -/
theorem boundedVectors_eq_classes (hw : V.weight = 0) (K : ℕ) (hi : x ∈ V.patch i) :
    boundedVectors V.label (V.Q i) (V.H i x) K =
      {v | ∃ p : V.BoundedClass K, p.x = x ∧ p.chart = i ∧ p.v = v} := by
  have hp := V.polarized _ _ hi
  rw [hw] at hp
  ext v
  constructor
  · rintro ⟨hv, hh, hb⟩
    exact ⟨⟨x, i, hi, v, hv, (hp.piece_zero_iff_step hv.real).mpr hh, hb⟩, rfl, rfl, rfl⟩
  · rintro ⟨p, rfl, rfl, rfl⟩
    exact ⟨p.integral, piece_le_step le_rfl p.hodge, p.bound⟩

private theorem mem_selection_iff (hw : V.weight = 0) (S : Set (V.BoundedClass K))
    (hs : ∀ p q, V.ClassStep K p q → p ∈ S → q ∈ S) (hi : x ∈ V.patch i) :
    x ∈ BoundedClass.x '' S ↔ ∃ v ∈ boundedVectors V.label (V.Q i) (V.H i x) K,
      ∃ p ∈ S, p.chart = i ∧ p.v = v := by
  rw [V.boundedVectors_eq_classes hw K hi]
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨q, hq, hqi, hh⟩ := p.exists_rechart (hpx.symm ▸ hi)
    exact ⟨q.v, ⟨q, hq.trans hpx, hqi, rfl⟩, q, hs p q hh hp, hqi, rfl⟩
  · rintro ⟨v, ⟨q, hqx, hqi, hq⟩, p, hp, hpi, hv⟩
    exact ⟨q, hs p q (Or.inl ⟨hpi.trans hqi.symm, hv.trans hq.symm⟩) hp, hqx⟩

theorem near_boundedVectors_subset (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (K : ℕ) (hi : x ∈ V.patch i) :
    M.Near x (fun y => y ∈ V.patch i ∧ boundedVectors V.label (V.Q i) (V.H i y) K ⊆
      boundedVectors V.label (V.Q i) (V.H i x) K) := by
  obtain ⟨B⟩ := hs.exists_local_plot x
  apply B.near_of_eventually
  have hp := B.plot.eventually_of_near (V.openPatch i _ (B.center.symm ▸ hi))
  obtain ⟨F, hF⟩ := V.transversality i d B.g B.plot hp
  have hc : ContinuousAt F 0 :=
    continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun l => (hF.analytic j l).continuousAt
  have hf : ∀ᶠ t in 𝓝 0, F t ∈ polarizedFrames 0 V.label (V.Q i) ∧
      boundedVectors V.label (V.Q i) (F t) K = boundedVectors V.label (V.Q i) (V.H i (B.g t)) K := by
    filter_upwards [hp, hF.flags] with t ht h
    exact ⟨⟨h.1, _, hw ▸ V.polarized _ _ ht, h.2⟩, boundedVectors_eq_of_step_eq (h.2 0) K⟩
  have h₀ := hf.self_of_nhds
  rw [B.center] at h₀
  filter_upwards [hp, hf, hc.eventually (eventually_boundedVectors_subset h₀.1 K)] with t ht hv hh
  exact ⟨ht, hv.2.symm.subset.trans ((hh hv.1).trans h₀.2.subset)⟩

/-- Zariski upper semicontinuity of the count at each bound
suffices for algebraicity of all invariant selections and
finiteness of their component cover. -/
theorem boundedComponents_of_closed_counts (hw : V.weight = 0) (hs : M.SmoothOfDim d)
    (hc : ∀ K l : ℕ, IsClosed {x | l ≤ V.classCount K x}) : V.HasBoundedComponents := by
  apply (V.boundedComponents_iff_closedClassImages hw hs).mpr
  intro K S he
  have ha : IsClosed (M.value ⁻¹' (BoundedClass.x '' S)) := by
    apply isOpen_compl_iff.mp
    refine (M.isOpen_points_iff _).mpr fun x hx => ?_
    exact ProjectiveModel.PlotAnalyticSet.near_compl (V.analytic_class_image hw S he) hs hx
  apply M.isClosed_of_count_strata (hc K) ha
  intro x
  have hi := V.covers x
  refine (V.near_boundedVectors_subset hw hs K hi).mono fun y hy heq => ?_
  have hf := finite_boundedVectors (hw ▸ (V.polarized _ _ hi).mem_polarizedFrames) K
  rw [V.classCount_eq K hy.1, V.classCount_eq K hi] at heq
  rw [V.mem_selection_iff hw S he hy.1, V.mem_selection_iff hw S he hi,
    eq_of_subset_of_ncard_le hy.2 heq.ge hf]

end ZilberPink.Coordinates.Variation
