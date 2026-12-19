import ZilberPink.ZTChart
import ZilberPink.YPUniversal
import Mathlib.Analysis.Convex.Contractible

/-!
# Simply connected neighborhoods on a smooth base
-/

namespace ZilberPink.Coordinates.TraceBound

open Set Filter Metric
open scoped Topology

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ} {x : Y} (A : Parameter x d)

include A in
theorem Parameter.simple {U : Set Y} (hu : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsSimplyConnected V := by
  obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp (inter_mem A.qc hu)
  obtain ⟨r, hp, h⟩ := Metric.mem_nhds_iff.mp (A.gc.and (A.to_center.eventually (ho.mem_nhds hx)))
  let B := ball (0 : Vec d) r
  let V := W ∩ A.q ⁻¹' B
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem (ho.mem_nhds hy.1) ((hW hy.1).1.1.preimage_mem_nhds (isOpen_ball.mem_nhds hy.2))
  have hg : MapsTo A.g B V := by
    intro t ht
    exact ⟨(h ht).2, show A.q (A.g t) ∈ B by rwa [(h ht).1.2]⟩
  have hg' : ContinuousOn A.g B := fun _ ht => (h ht).1.1.continuousWithinAt
  have hq' : ContinuousOn A.q V := fun _ hy => (hW hy.1).1.1.continuousWithinAt
  let e : V ≃ₜ B :=
    { toFun := fun y => ⟨A.q y, y.property.2⟩
      invFun := fun t => ⟨A.g t, hg t.property⟩
      left_inv := fun y => Subtype.ext (hW y.property.1).1.2
      right_inv := fun t => Subtype.ext (h t.property).1.2
      continuous_toFun := (continuousOn_iff_continuous_restrict.mp hq').subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_restrict.mp hg').subtype_mk _ }
  have hz : x ∈ V := ⟨hx, by change A.q x ∈ B; rw [A.origin]; exact mem_ball_self hp⟩
  haveI : ContractibleSpace B := (convex_ball (0 : Vec d) r).contractibleSpace ⟨_, mem_ball_self hp⟩
  exact ⟨V, fun _ hy => (hW hy.1).2, hV, hz, e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance⟩

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem base_hasBasis (hs : M.Smooth) : PathCover.HasBasis M.Points := by
  intro U ho x hx
  obtain ⟨B, _⟩ := base_parameter hs.2 x
  exact B.simple (ho.mem_nhds hx)

theorem base_covering (hs : M.Smooth) (x : M.Points) :
    IsCoveringMap (PathCover.Total.proj (z := x)) := PathCover.isCoveringMap (base_hasBasis hs) _

theorem base_simplyConnected (hs : M.Smooth) (x : M.Points) :
    SimplyConnectedSpace (PathCover.Total x) := PathCover.simplyConnected (base_hasBasis hs) _

end ZilberPink.Coordinates.TraceBound
