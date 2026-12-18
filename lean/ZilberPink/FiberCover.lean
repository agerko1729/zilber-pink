import ZilberPink.FiberPatch

/-!
# A finite cover of nearby fibers

For a constructible set, some points can disappear on the
central fiber. Take centers on the fiber of the closure.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter Set
open scoped Topology

variable {d : ℕ} {x : Vec d} {S : Set (Vec d × ℂ)} {w : ℂ}

theorem Vertical.closure (h : Vertical S x w) : Vertical (_root_.closure S) x w := by
  obtain ⟨f, ha, hn, hf⟩ := h
  refine ⟨f, ha, hn, ?_⟩
  filter_upwards [ha.eventually_analyticAt, eventually_eventually_nhds.mpr hf] with u hu he hm
  by_contra hne
  obtain ⟨v, hv, h₁, h₂⟩ := ((mem_closure_iff_frequently.mp hm).and_eventually
    (he.and (hu.continuousAt.eventually_ne hne))).exists
  exact h₂ (h₁ hv)

theorem Vertical.isolated (h : Vertical S x w) : ∀ᶠ z in 𝓝 w, (x, z) ∈ S → z = w := by
  obtain ⟨f, ha, hn, hf⟩ := h
  obtain ⟨m, c, _, hc, he⟩ := prepare_at ha hn
  have ht : Tendsto (fun z => (x, z)) (𝓝 w) (𝓝 (x, w)) := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually hf, ht.eventually he] with z hz he hm
  have he' := he.mp (hz hm)
  rw [hc, monic_zero] at he'
  exact sub_eq_zero.mp (not_ne_iff.mp fun hn => pow_ne_zero m hn he')

/-- Local boundedness in the vertical variable. -/
def BoundedNear (S : Set (Vec d × ℂ)) (x : Vec d) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ S → z ∈ K

theorem BoundedNear.mono (h : BoundedNear S x) {T : Set (Vec d × ℂ)} (ht : T ⊆ S) :
    BoundedNear T x := by
  obtain ⟨K, hk, he⟩ := h
  exact ⟨K, hk, he.mono fun _ h z hz => h z (ht hz)⟩

theorem boundedNear_of_growth {C : ℝ} (hc : ∀ u ∈ S, ‖u.2‖ ≤ C * ‖u.1‖) (x : Vec d) :
    BoundedNear S x := by
  have h : Continuous (fun y : Vec d => C * ‖y‖) := by fun_prop
  have he := h.continuousAt.eventually_lt continuousAt_const (lt_add_one (C * ‖x‖))
  refine ⟨Metric.closedBall 0 (C * ‖x‖ + 1), isCompact_closedBall _ _, ?_⟩
  filter_upwards [he] with y hy z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hc _ hz).trans hy.le

theorem BoundedNear.finite_centers (hb : BoundedNear S x) (hv : ∀ w, Vertical S x w) :
    ∃ F : Finset ℂ, ∀ U : ℂ → Set ℂ, (∀ w ∈ F, U w ∈ 𝓝 w) →
      ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ S → ∃ w ∈ F, z ∈ U w := by
  obtain ⟨K, hc, hb⟩ := hb
  let V := fun w => interior {z | (x, z) ∈ closure S → z = w}
  have hV : K ⊆ ⋃ w, V w := fun w _ =>
    mem_iUnion.mpr ⟨w, mem_interior_iff_mem_nhds.mpr (hv w).closure.isolated⟩
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover V (fun _ => isOpen_interior) hV
  refine ⟨F, fun U hU => ?_⟩
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ K, (y, z) ∈ S → ∃ w ∈ F, z ∈ U w := by
    apply hc.eventually_forall_of_forall_eventually
    intro z hz
    by_cases hm : (x, z) ∈ closure S
    · obtain ⟨w, hw, hh⟩ := mem_iUnion₂.mp (hF hz)
      have he : z = w := interior_subset hh hm
      subst w
      filter_upwards [(continuous_snd.tendsto (x, z)).eventually (hU z hw)] with t ht _
      exact ⟨z, hw, ht⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hm] with t ht h
    exact (ht (subset_closure h)).elim
  exact (hb.and h).mono fun _ h z hz => h.2 z (h.1 z hz) hz

theorem separated_centers (F : Finset ℂ) : ∃ U : ℂ → Set ℂ,
    (∀ w, U w ∈ 𝓝 w) ∧ (F : Set ℂ).PairwiseDisjoint U := by
  let U := fun w => {z | ∀ y ∈ F, w ≠ y → dist z w < dist z y}
  refine ⟨U, fun w => (eventually_all_finset F).mpr (fun y _ => ?_), ?_⟩
  · by_cases h : w = y
    · exact .of_forall fun _ hn => (hn h).elim
    have he : dist w w < dist w y := by simpa using dist_pos.mpr h
    have hw : Continuous (fun z => dist z w) := by fun_prop
    have hy : Continuous (fun z => dist z y) := by fun_prop
    exact (hw.continuousAt.eventually_lt hy.continuousAt he).mono fun _ hh _ => hh
  · intro u hu v hv hn
    exact Set.disjoint_left.mpr fun _ ha hb => (ha v hv hn).not_gt (hb u hu hn.symm)

end ZilberPink.Coordinates.Weierstrass
