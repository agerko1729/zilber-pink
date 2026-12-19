import ZilberPink.YPRegion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Simply connected neighborhoods on a punctured line

For an open subset of a real normed space, small open
balls form a simply connected basis. Removing finitely
many points from the complex plane preserves path
connectedness.
-/

namespace ZilberPink.PathCover

open Set Topology

theorem hasBasis_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (ha : IsOpen A) : HasBasis A := by
  intro U hu x hx
  have ho := ha.isOpenMap_subtype_val U hu
  obtain ⟨r,hr,hh⟩ := Metric.isOpen_iff.mp ho x.val (mem_image_of_mem _ hx)
  let B := Metric.ball x.val r
  let V : Set A := Subtype.val ⁻¹' B
  have hv : V ⊆ U := by
    intro y hy
    obtain ⟨t,ht,he⟩ := hh hy
    exact Subtype.ext he ▸ ht
  have he : Subtype.val '' V = B := by
    refine Subset.antisymm (image_preimage_subset ..) fun t ht => ?_
    obtain ⟨y,_,rfl⟩ := hh ht
    exact ⟨y,ht,rfl⟩
  refine ⟨V,hv,Metric.isOpen_ball.preimage continuous_subtype_val,Metric.mem_ball_self hr,?_⟩
  apply IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  rw [he]
  haveI : ContractibleSpace B := (convex_ball _ _).contractibleSpace ⟨x.val,Metric.mem_ball_self hr⟩
  exact inferInstanceAs (SimplyConnectedSpace B)

abbrev punctured (P : Finset ℂ) : Set ℂ := (P : Set ℂ)ᶜ

theorem isOpen_punctured (P : Finset ℂ) : IsOpen (punctured P) := P.finite_toSet.isClosed.isOpen_compl

theorem pathConnected_punctured (P : Finset ℂ) : PathConnectedSpace (punctured P) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (P.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num))

end ZilberPink.PathCover
