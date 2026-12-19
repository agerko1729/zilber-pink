import ZilberPink.ParallelPlane
import ZilberPink.ProjectiveArc
import ZilberPink.ArcSheet

/-!
# Paths from arbitrary chart points to the affine normalization open
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)

def chartRegion (V : Set (Vec n)) : Set M.Points :=
  {t | M.rep (M.value t) F.j ≠ 0 ∧ M.chart F.j (M.value t) ∈ V}

theorem joined_region [IrreducibleSpace X] {V : Set (Vec n)} (ho : IsOpen V) {x : X}
    (hx : M.point x ∈ F.chartRegion V) : ∃ v : F.region, JoinedIn (F.chartRegion V) (M.point x) v.val := by
  let P := fun y => M.point y ∈ F.chartRegion V
  have hn : M.Near x P := ⟨F.j,hx.1,V,ho.mem_nhds hx.2,fun _ hj hv => ⟨hj,hv⟩⟩
  obtain ⟨w,hw⟩ := F.nonempty
  have h : ¬ ((whole X) : Set X) ⊆ F.Uᶜ := fun h => h (mem_univ w) hw
  obtain ⟨u,hu,h₀,hv⟩ := M.exists_arc_diff F.openU.isClosed_compl h (mem_univ _) hn
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t ∈ {x | P x} := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · rw [h₀]
      exact hx
    exact (hv _ ⟨ht',ht.2⟩).1
  obtain ⟨γ,hγ⟩ := ProjectiveModel.exists_path_of_arc hu hp
  refine ⟨⟨M.point (u 1),not_not.mp (hv _ ⟨zero_lt_one,le_rfl⟩).2.2⟩,?_⟩
  rw [← h₀]
  exact ⟨γ,fun t => hγ (mem_range_self t)⟩

theorem position_injective : Injective (F.position A) := by
  intro u v h
  have he : M.chart F.j (M.value u.val) = M.chart F.j (M.value v.val) := congrArg Fin.tail h
  exact Subtype.ext (congrArg M.point (eq_of_chart_eq (F.coord_ne _ u.property) (F.coord_ne _ v.property) he))

local instance : Nonempty F.region := ⟨⟨M.point F.nonempty.choose,F.nonempty.choose_spec⟩⟩

def ambient (v : Vec (n+1)) : M.Points := (invFun (F.position A) v).val

theorem ambient_position (u : F.region) : F.ambient A (F.position A u) = u.val :=
  congrArg Subtype.val (leftInverse_invFun (F.position_injective A) u)

theorem ambient_mem (v : Vec (n+1)) (hv : v ∈ range (F.position A)) :
    M.rep (M.value (F.ambient A v)) F.j ≠ 0 ∧ M.chart F.j (M.value (F.ambient A v)) = Fin.tail v := by
  obtain ⟨u,rfl⟩ := hv
  rw [ambient_position]
  exact ⟨F.coord_ne _ u.property,rfl⟩

theorem ambient_continuous : ContinuousOn (F.ambient A) (range (F.position A)) := by
  intro v hv U hU
  obtain ⟨hj,he⟩ := F.ambient_mem A v hv
  obtain ⟨W,hW,hh⟩ := ((M.eventually_point_iff (M.value (F.ambient A v)) (· ∈ U)).mp hU).in_chart hj
  rw [he] at hW
  have hc : Continuous (Fin.tail : Vec (n+1) → Vec n) := continuous_pi fun i => continuous_apply i.succ
  change ∀ᶠ t in 𝓝[range (F.position A)] v, F.ambient A t ∈ U
  filter_upwards [self_mem_nhdsWithin,hc.continuousWithinAt.eventually hW] with t ht hw
  obtain ⟨hj,he⟩ := F.ambient_mem A t ht
  exact hh (M.value (F.ambient A t)) hj (he.symm ▸ hw)

theorem ambient_joined {V : Set (Vec n)} {W : Set (Vec (n+1))} (hw : W ⊆ range (F.position A))
    (hh : MapsTo Fin.tail W V) {u v : Vec (n+1)} (h : JoinedIn W u v) :
    JoinedIn (F.chartRegion V) (F.ambient A u) (F.ambient A v) := by
  apply (h.map_continuousOn ((F.ambient_continuous A).mono hw)).mono
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨hj,he⟩ := F.ambient_mem A _ (hw ht)
  exact ⟨hj,he.symm ▸ hh ht⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
