import ZilberPink.DominantGraphSpecial
import ZilberPink.AffinePowerJoint
import ZilberPink.EllipticFactorFull
import ZilberPink.CorrespondencePointCurves
import ZilberPink.BBTSquareNodeArithmetic

/-!
# The elliptic square witnesses rigidity of the twice-punctured affine line
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates ModelObj DominantMap AffineLine

namespace PeriodSquare

theorem period_dim (Y : Subvariety Plane) : pair.data.p Y = sdim Y := by
  let z := Classical.arbitrary origin.X
  have hi : Injective coords := values_axes ▸ injective_axes
  have h := separates_coords.period_bound (D:=origin) (plane.M.regular_const origin.M z)
    (fun x y he => hi (congrArg Prod.snd he)) Y
  rw [origin_dimension,zero_add] at h
  exact (pair.period_le_sdim Y).antisymm h

theorem diagonal_bound : DiagonalBound Factors.line := by
  let C : Subvariety Plane := diagonal Factors.line
  have hd : sdim C = 1 := (identity Factors.line).graph_dim.trans (sdim_whole twice)
  have ha : pair.data.a C ≤ 1 := by
    obtain ⟨x,hx,he⟩ := (pair.domain_isGreatest C).1
    have hh : x.fst = x.snd := ((identity Factors.line).mem_graph x).mp hx
    rw [← he,pointRank_eq,hh]
    exact (pairRank_le_one_iff _ _).mpr (Or.inr (Or.inr
      (ShiftPlane.periodMatch_of_eq (coord_notMem _) (coord_notMem _) rfl)))
  refine ⟨4,pair,fun S hS => ?_⟩
  have hh : sdim C < sdim S := sdim_strictMono smooth_plane.1 hS
  exact ha.trans_lt (hd.ge.trans_lt (hh.trans_le (period_dim S).ge))

end PeriodSquare
end
end ZilberPink.Legendre
