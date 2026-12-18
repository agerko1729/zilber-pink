import ZilberPink.LocalGroupContainment

/-!
# Local constancy of point-group containment

In a fixed marking, the largest point group on a small parameter
ball is attained densely. Every local bound near a point of the
plot must therefore contain this group. Recovering parameters gives
the same criterion throughout a relative classical neighborhood.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

/-- Containment in `G` on the classical germ of `Y` at `x`, in marking `i`. -/
def GroupGerm (Y : Subvariety X) (i : X) (G : Set (Mat r)) (x : X) : Prop :=
  M.Near x (fun z => z ∈ (Y : Set X) → z ∈ V.patch i ∧ V.markedGroup i z ⊆ G)

variable {Y : Subvariety X} {i x : X} {G H : Set (Mat r)}

theorem GroupGerm.self {V : Variation M r} (h : V.GroupGerm Y i G x) (hx : x ∈ (Y : Set X)) :
    x ∈ V.patch i ∧ V.markedGroup i x ⊆ G :=
  ProjectiveModel.Near.self h hx

theorem GroupGerm.mono {V : Variation M r} (h : V.GroupGerm Y i G x) (hle : G ⊆ H) :
    V.GroupGerm Y i H x :=
  ProjectiveModel.Near.mono h fun _ hz hY => ⟨(hz hY).1, (hz hY).2.trans hle⟩

/-- One point group tests all fixed targets simultaneously near the center. -/
theorem exists_groupGerm_test (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i) :
    ∃ z ∈ (Y : Set X), z ∈ V.patch i ∧
      M.Near x (fun y => y ∈ (Y : Set X) → ∀ G : Set (Mat r),
        V.GroupGerm Y i G y ↔ V.markedGroup i z ⊆ G) := by
  obtain ⟨ε, he, u, hu, hb, hd, hn⟩ := V.exists_generic_local_group A hi
  let B := Metric.ball (0 : Vec d) ε
  refine ⟨A.g u, (hb u hu).1, (hb u hu).2.1, ?_⟩
  apply A.near_on_of_eventually (A.center ▸ A.lands.self_of_nhds)
  have hbound : ∀ᶠ t in 𝓝 0, V.GroupGerm Y i (V.markedGroup i (A.g u)) (A.g t) :=
    A.plot.eventually_of_near (A.center.symm ▸ hn.near)
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) he, A.plot.eventually_plot, hbound]
    with t ht hf hmax G
  refine ⟨fun h => ?_, hmax.mono⟩
  let P := fun z => z ∈ (Y : Set X) → z ∈ V.patch i ∧ V.markedGroup i z ⊆ G
  have hg : ∀ᶠ v in 𝓝 (0 : Vec d), P (A.g (t + v)) :=
    hf.eventually_of_near (P := P) (by simpa only [add_zero] using h)
  have hsub : Tendsto (fun s : Vec d => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun s : Vec d => s - t)).tendsto t
  have hloc : ∀ᶠ s in 𝓝 t, P (A.g s) := by
    simpa only [add_sub_cancel] using hsub.eventually hg
  have hrel : ∀ᶠ s : B in 𝓝 (⟨t, ht⟩ : B), P (A.g s) :=
    (continuous_subtype_val.tendsto (⟨t, ht⟩ : B)).eventually hloc
  obtain ⟨s, hs, hG⟩ := ((mem_closure_iff_frequently.mp (hd ⟨t, ht⟩)).and_eventually hrel).exists
  exact hs ▸ (hG (hb s s.property).1).2

/-- Germ containment is locally constant on the parametrized subset.
The target may be any set of matrices. -/
theorem near_groupGerm_iff (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (G : Set (Mat r)) :
    M.Near x (fun y => y ∈ (Y : Set X) → (V.GroupGerm Y i G y ↔ V.GroupGerm Y i G x)) := by
  obtain ⟨_, _, _, hn⟩ := V.exists_groupGerm_test A hi
  have hx := hn.self (A.center ▸ A.lands.self_of_nhds) G
  exact hn.mono fun _ h hy => (h hy G).trans hx.symm

theorem groupGerm_of_max [IrreducibleSpace X] (A : M.LocalPlot (Y : Set X) x d)
    (hi : x ∈ V.patch i) (hm : V.dimPointLie x = V.data.g Y) :
    V.GroupGerm Y i (V.markedGroup i x) x :=
  V.near_markedGroup_of_max A hi hm

end ZilberPink.Coordinates.Variation
