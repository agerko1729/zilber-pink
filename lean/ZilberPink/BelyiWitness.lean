import ZilberPink.BelyiCubic
import ZilberPink.BelyiPush
import ZilberPink.TransvectionExamples

/-!
# A three-point system with an exceptional fiber
-/

namespace ZilberPink.Legendre.Dilation

open Coordinates Set AffineLine
noncomputable section
local notation "L" => ThreePointOptima.base {0,1}

/-- The center survives the cubic covering. Its orbit dimension drops
by at least two in the induced weight-zero variation. -/
theorem three_point_witness :
    ∃ W : WeightedVariation (L).M 0, 4 ≤ W.r ∧ W.V.data.p (whole (L).X) = 1 ∧
      2 ≤ W.V.data.a (whole (L).X) ∧ (∀ z, 4 ≤ W.V.monodromyDimension z) ∧
      ∃ x ∈ W.V.exceptionalPoints, coord x = 1/2 := by
  have h : (1/2:ℂ) ≠ 0 := by norm_num
  have hp : (1/2:ℂ) ≠ 1 := by norm_num
  have hm : (1/2:ℂ) ≠ -1 := by norm_num
  let C := cubicCover
  let x := C.f (center h)
  obtain ⟨_,ht,hr⟩ := independent_ranks h hp hm (center h)
  obtain ⟨W,hw,he⟩ := ProjectiveModel.RegularInCharts.exists_exceptional_push
    (A := ThreePointOptima.base (poles (1/2))) (B := L) C.regular C.onto C.finite C.cover (system h)
  have hx : W.V.pointOrbitRank x + 2 ≤ W.V.data.a (whole (L).X) :=
    he (show (system h).pointOrbitRank (center h) + 2 ≤ (system h).data.a (whole _) by rw [center_rank,hr]; norm_num)
  have hd : 0 ≤ W.V.pointOrbitRank x := Filtered.rank_nonneg _ _
  have ha : 2 ≤ W.V.data.a (whole (L).X) := by omega
  have hv : W.V.data.p (whole (L).X) = 1 :=
    le_antisymm ((W.V.period_le_sdim _).trans (sdim_whole _).le) (ht.symm.trans_le hw)
  refine ⟨W,?_,hv,ha,?_,x,hx,cubic_center h⟩
  · by_contra! hn
    have hu := W.V.domain_le_one_low_rank (by omega) (whole (L).X)
    omega
  intro z
  by_contra! hn
  have hs := W.V.spread_of_small_monodromy (L).smooth z (by omega)
  have hu := (W.V.orbitSpreadLE_iff (whole (L).X)).mp hs x (mem_univ _)
  omega

end
end ZilberPink.Legendre.Dilation
