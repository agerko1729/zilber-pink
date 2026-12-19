import ZilberPink.AdherenceChart
import ZilberPink.PatchProjection
import ZilberPink.FiberImage

/-!
# A fixed neighborhood for projecting all local tests
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open Weierstrass
namespace VerticalChart
variable {d : ℕ} {S U : Set (Vec d × ℂ)} {I : Type} [Finite I]

abbrev Patch (S : Set (Vec d × ℂ)) (I : Type) := FiberPatch S 0 0 I (fun D => ∀ i, i ∈ D)

structure Window (a : Patch S I) (U : Set (Vec d × ℂ)) where
  W : Set (Vec d)
  K : Set ℂ
  opened : IsOpen W
  center : 0 ∈ W
  compact : IsCompact K
  inside : K ⊆ interior a.U
  lands : W ×ˢ a.U ⊆ U
  roots : ∀ y ∈ W, ∀ z, z ∈ a.roots y ↔ (y,z) ∈ S ∧ z ∈ a.U
  small : ∀ y ∈ W, ∀ z ∈ a.roots y, z ∈ K
  coeff : ∀ y ∈ W, AnalyticAt ℂ a.c y ∧ ∀ i, AnalyticAt ℂ (a.r i) y
  unique : ∀ z ∈ a.roots 0, z = 0

theorem exists_window (h : Vertical S 0 0) (hs : ZerosAt S (0,0)) (hu : U ∈ 𝓝 (0,0)) :
    ∃ (I : Type) (_ : Finite I) (a : Patch S I), Nonempty (Window a U) := by
  obtain ⟨V,hV,T,hT,hsub⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨I,hI,a,ha⟩ := h.zero_patch hs (inter_mem hT h.isolated)
  letI := hI
  obtain ⟨K,hK,h0,hKU⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr a.near)
  have hr := eventually_all_roots a.analytic a.center
    ((continuous_snd.tendsto ((0 : Vec d),(0 : ℂ))).eventually (mem_interior_iff_mem_nhds.mp h0))
  have small : ∀ᶠ y in 𝓝 (0 : Vec d), ∀ z ∈ a.roots y, z ∈ K := by
    filter_upwards [hr,a.eq,a.mem_roots] with y hy he hm z hz
    apply hy z
    exact ((he z).mp (by simpa using (hm z).mp hz)).1
  have hc := a.analytic.eventually_analyticAt.and (eventually_all.mpr (fun i => (a.tests i).eventually_analyticAt))
  obtain ⟨W,hW,ho,h0W⟩ := mem_nhds_iff.mp (inter_mem hV ((a.mem_roots.and small).and hc))
  refine ⟨I,hI,a,⟨W,K,ho,h0W,hK,hKU,?_,fun _ hy => (hW hy).2.1.1,
    fun _ hy => (hW hy).2.1.2,fun _ hy => (hW hy).2.2,?_⟩⟩
  · exact fun _ hu => hsub ⟨(hW hu.1).1,(ha hu.2).1⟩
  intro z hz
  obtain ⟨hz,hu⟩ := (a.mem_roots.self_of_nhds z).mp hz
  exact (ha hu).2 hz

end VerticalChart
end
end ZilberPink.ComplexGerms
