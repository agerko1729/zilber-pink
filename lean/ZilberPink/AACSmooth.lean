import ZilberPink.AACDense
import ZilberPink.GOOpenPaths
import ZilberPink.ZTBasis

/-!
# The fundamental group of a nonempty Zariski open
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty)

include ho hn

theorem dense_in_points : Dense (M.value ⁻¹' U) := by
  intro y
  refine mem_closure_iff_nhds.mpr fun W hW => ?_
  have h := (M.eventually_point_iff (M.value y) (· ∈ W)).mp hW
  obtain ⟨x,hx,h⟩ := M.exists_in_open_near ho hn h
  exact ⟨M.point x, h, hx⟩

theorem local_paths_in_points (hs : M.Smooth) : PathCover.LocalPaths (M.value ⁻¹' U) := by
  intro x W hW
  have h := (M.eventually_point_iff (M.value x) (· ∈ W)).mp hW
  obtain ⟨T,ht,_,hp⟩ := M.exists_local_paths_in_open hs ho hn (P := M.point ⁻¹' W) h
  exact ⟨M.value ⁻¹' T, (M.eventually_point_iff (M.value x) _).mpr ht, fun _ hy _ hz => hp _ hy _ hz⟩

omit hn in
theorem open_fundamental_surjective (hs : M.Smooth) (z : M.value ⁻¹' U) :
    Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(M.value ⁻¹' U), M.Points)) z) := by
  have h : U.Nonempty := ⟨M.value z.val, z.property⟩
  exact PathCover.dense_surjective (TraceBound.base_hasBasis hs) (M.dense_in_points ho h)
    (M.local_paths_in_points ho h hs) z

end ZilberPink.Coordinates.ProjectiveModel
