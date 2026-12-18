import ZilberPink.ComplexPoints
import ZilberPink.GradeLimit
import ZilberPink.GroupGerm
import ZilberPink.PrimeChartPlot

/-!
# A marked sheet accumulating at a prescribed flag

The sheet consists of points outside the exceptional set where the
group bound holds on the entire relative germ. It need not contain
the center. Its classical closure still satisfies the pointwise
group bound when the base is smooth.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

def orbitSheet (Y : Subvariety X) (i : X) (G : Set (Mat r)) (E : Set X) : Set M.Points :=
  {u | M.value u ∈ (Y : Set X) ∧ M.value u ∉ E ∧ V.GroupGerm Y i G (M.value u)}

variable {Y : Subvariety X} {i x : X} {G : Set (Mat r)} {E : Set X}

theorem near_orbitSheet (hE : IsClosed E) (hx : M.point x ∈ V.orbitSheet Y i G E) :
    M.Near x (fun y => y ∈ (Y : Set X) → M.point y ∈ V.orbitSheet Y i G E) := by
  have hg : M.Near x (fun y => V.GroupGerm Y i G y) := ProjectiveModel.Near.near hx.2.2
  exact ((M.near_of_isOpen hE.isOpen_compl hx.2.1).and hg).mono fun _ h hy => ⟨hy, h.1, h.2⟩

theorem closure_orbitSheet_subset :
    closure (V.orbitSheet Y i G E) ⊆ M.value ⁻¹' (Y : Set X) :=
  closure_minimal (fun _ h => h.1) (Y.isClosed.preimage M.continuous_value)

theorem mem_orbitSheet_of_mem_closure
    (hEplot : ∀ y ∈ (Y : Set X), y ∉ E → Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat))
    (hi : x ∈ V.patch i) (hxE : x ∉ E) (hcl : M.point x ∈ closure (V.orbitSheet Y i G E)) :
    M.point x ∈ V.orbitSheet Y i G E := by
  have hx : x ∈ (Y : Set X) := V.closure_orbitSheet_subset hcl
  obtain ⟨A⟩ := hEplot x hx hxE
  have hn : ∀ᶠ z in 𝓝 (M.point x), M.value z ∈ (Y : Set X) →
      (V.GroupGerm Y i G (M.value z) ↔ V.GroupGerm Y i G x) :=
    (M.eventually_point_iff x _).mpr (V.near_groupGerm_iff A.toLocalPlot hi G)
  obtain ⟨z, hz, hh⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hn).exists
  exact ⟨hx, hxE, (hh hz.1).mp hz.2.2⟩

variable [IrreducibleSpace X]

/-- A single group realizing the generic orbit rank at the center
controls whole relative germs at points accumulating there. -/
theorem exists_orbitSheet (hc : AnalyticCover M (Y : Set X)) (hx : x ∈ (Y : Set X))
    (hi : x ∈ V.patch i) (hE : IsClosed E) (hn : ¬(Y : Set X) ⊆ E)
    (hEplot : ∀ y ∈ (Y : Set X), y ∉ E → Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat)) :
    ∃ (G : Set (Mat r)) (hG : RationalGroup G), V.markedGroup i x ⊆ G ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (lieSpace hG) = V.data.a Y ∧
      M.point x ∈ closure (V.orbitSheet Y i G E) := by
  obtain ⟨C, ha⟩ := hc
  obtain ⟨j, t, ht, rfl⟩ := C.covers hx
  let f := (C.chart j).f
  have hf := ProjectiveModel.continuousOn_point_of_plots (ha j).2.2
  have hp : ∀ᶠ v in 𝓝 t, f v ∈ V.patch i :=
    (hf.continuousAt ((ha j).1.mem_nhds ht)).eventually
      ((M.eventually_point_iff (f t) (fun u => M.value u ∈ V.patch i)).mpr (V.openPatch i _ hi))
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (hp.and ((ha j).1.mem_nhds ht))
  obtain ⟨u, hu, _, hr⟩ := V.exists_largest_on_marked_chart C ha j Metric.isOpen_ball
    (Metric.isConnected_ball he) (fun _ h => (hb h).2) (fun _ h => (hb h).1)
  obtain ⟨hle, hrank⟩ := hr t (Metric.mem_ball_self he)
  refine ⟨V.markedGroup i (f u), V.markedGroup_rational (hb hu).1, hle, hrank, ?_⟩
  obtain ⟨hoE, hdE⟩ := C.dense_avoid ha hE hn j
  obtain ⟨_, hd⟩ := V.global_ranks_on_charts C
    (fun k => V.localRanks_of_connected (ha k).1 (ha k).2.1 (ha k).2.2) j
  apply mem_closure_iff.mpr
  intro O ho hxO
  let S := {v : (C.chart j).U | v.val ∈ Metric.ball t ε ∧ M.point (f v) ∈ O}
  have hS : IsOpen S := (Metric.isOpen_ball.preimage continuous_subtype_val).inter
    (ho.preimage hf.restrict)
  obtain ⟨v, hv, hvS⟩ := hdE.exists_mem_open hS ⟨⟨t, ht⟩, Metric.mem_ball_self he, hxO⟩
  obtain ⟨z, hg, hz, hzE⟩ := hd.exists_mem_open (hS.inter hoE) ⟨v, hvS, hv⟩
  have hzY := C.lands j z.property
  obtain ⟨A⟩ := hEplot (f z) hzY hzE
  exact ⟨M.point (f z), hz.2, hzY, hzE,
    (V.groupGerm_of_max A.toLocalPlot (hb hz.1).1 hg).mono (hr z hz.1).1⟩

/-- On a smooth base, even the points of the closure in the exceptional
set satisfy the pointwise bound within the chosen marking. -/
theorem markedGroup_subset_of_mem_closure_orbitSheet (hs : M.Smooth) (hG : RationalGroup G)
    (hi : x ∈ V.patch i) (hcl : M.point x ∈ closure (V.orbitSheet Y i G E)) :
    V.markedGroup i x ⊆ G := by
  have hf := mem_closure_iff_frequently.mp hcl
  obtain ⟨z, hz⟩ := hf.exists
  obtain ⟨hzi, hsub⟩ := hz.2.2.self hz.1
  have hT := (torus_le_pointGroup V.weight V.label (V.H i (M.value z))).trans hsub
  apply (hG.grade_mem_iff (V.polarized i x hi).basis (V.polarized i _ hzi).basis hT).mp
  let F := fun y => grade V.weight V.label (V.H i y)
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have ha : ContinuousAt (F ∘ P.g) 0 :=
    continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun l =>
      (V.grade_analyticAt P.plot (P.center.symm ▸ hi) k l).continuousAt
  change F x ∈ lieSpace hG
  by_contra hn
  have h₀ : (F ∘ P.g) 0 ∉ lieSpace hG := by simpa only [Function.comp_apply, P.center] using hn
  have hnear : M.Near x (fun y => F y ∉ lieSpace hG) :=
    (P.near_on_of_eventually (mem_univ x) (P := fun y => F y ∉ lieSpace hG)
      (ha.eventually ((lieSpace hG).closed_of_finiteDimensional.isOpen_compl.mem_nhds h₀))).mono
        fun y h => h (mem_univ y)
  have hnot := (M.eventually_point_iff x (fun u => F (M.value u) ∉ lieSpace hG)).mpr hnear
  obtain ⟨y, hy, hny⟩ := (hf.and_eventually hnot).exists
  obtain ⟨hyi, hle⟩ := hy.2.2.self hy.1
  exact hny (lieSpace_mono (V.markedGroup_rational hyi) hG hle (V.grade_mem_markedLie hyi))

end ZilberPink.Coordinates.Variation
