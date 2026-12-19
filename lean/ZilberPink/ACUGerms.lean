import ZilberPink.ACUEnds

/-!
# Incoming image germs away from puncture limits

At a value outside the compact pieces, the germ of the full
closed image is the supremum of the incoming disk germs. Both
the disk index and the parameter may vary in the supremum.
-/

namespace ZilberPink.PeriodEnds

open Filter Set Metric Coordinates.ProjectiveModel.CurveProjection
open scoped Topology

variable {Y I : Type} [TopologicalSpace Y] [T2Space Y] [Finite I]
    {S : Set Y} {q : I → ℂ → Y} {b : Y}

namespace EndFamily

variable (h : EndFamily S q)
include h

omit [Finite I] in
theorem isClosed_of_escapes {i : I} (hi : Escapes (q i)) : IsClosed (q i '' halfDisk) := by
  apply isClosed_of_closure_subset
  intro b hb
  by_contra hn
  exact hi b (cluster_of_omitted (fun t ht => (h.continuous i t ht).continuousWithinAt) hb hn)

omit [Finite I] in
theorem near_disk {i : I} (hi : Escapes (q i)) {A : Set Y}
    (ha : ∀ t ∈ halfDisk, q i t = b → A ∈ map (q i) (𝓝 t)) :
    ∀ᶠ y in 𝓝 b, y ∈ closure (q i '' halfDisk) → y ∈ A := by
  have hc : ∀ᶠ y in 𝓝 b, ∀ t ∈ closedBall (0 : ℂ) (1/2),
      t ≠ 0 → q i t = y → y ∈ A := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    by_cases h₀ : t = 0
    · subst t
      have hn := hi b
      rw [mapClusterPt_iff_frequently] at hn
      push Not at hn
      obtain ⟨U,hU,hn⟩ := hn
      filter_upwards [(continuous_fst.tendsto (b,(0:ℂ))).eventually hU,
        (continuous_snd.tendsto (b,(0:ℂ))).eventually (eventually_nhdsWithin_iff.mp hn)] with u hu hn ht he
      exact (hn ht (he.symm ▸ hu)).elim
    have ht' : t ∈ halfDisk := ⟨h₀,mem_closedBall_zero_iff.mp ht⟩
    by_cases he : q i t = b
    · have hh : ∀ᶠ s in 𝓝 t, q i s ∈ A := ha t ht' he
      filter_upwards [(continuous_snd.tendsto (b,t)).eventually hh] with u hu _ he
      exact he ▸ hu
    have hh : ContinuousAt (fun u : Y × ℂ => (q i u.2,u.1)) (b,t) :=
      ((h.continuous i t ht').comp_of_eq continuousAt_snd rfl).prodMk continuousAt_fst
    filter_upwards [hh.tendsto.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with u hu _ he
    exact (hu he).elim
  rw [(h.isClosed_of_escapes hi).closure_eq]
  filter_upwards [hc] with y hy hm
  obtain ⟨t,ht,he⟩ := hm
  exact hy t (mem_closedBall_zero_iff.mpr ht.2) ht.1 he

theorem germ_le {L : Filter Y} (hn : ∀ i, ¬ Escapes (q i) → b ∉ closure (q i '' halfDisk))
    (hl : ∀ i t, t ∈ halfDisk → q i t = b → map (q i) (𝓝 t) ≤ L) :
    𝓝[S] b ≤ L := by
  intro A hA
  have hp (i) : ∀ᶠ y in 𝓝 b, y ∈ closure (q i '' halfDisk) → y ∈ A := by
    by_cases hi : Escapes (q i)
    · exact h.near_disk hi fun t ht he => hl i t ht he hA
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hn i hi)] with y hy hm
    exact (hy hm).elim
  have hsub : S ⊆ ⋃ i, closure (q i '' halfDisk) := by
    rw [h.covers]
    exact closure_minimal (iUnion_mono fun _ => subset_closure) (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [eventually_all.mpr hp] with y hy hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hsub hm)
  exact hy i hi

omit [Finite I] [T2Space Y] in
theorem map_le_germ {i : I} {t : ℂ} (ht : t ∈ halfDisk) :
    map (q i) (𝓝 t) ≤ 𝓝[S] (q i t) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.continuous i t ht,h.lands i t ht⟩

end EndFamily
end ZilberPink.PeriodEnds
