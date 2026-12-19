import ZilberPink.LegendreSlopes

/-!
# A maximal joint orbit projects to a maximal orbit in each factor
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Dilation

open AffineLine
variable {c : ℂ}

theorem left_period (c : ℂ) : (left c).variation.data.p (whole (Space (poles c))) = 1 :=
  shifted_period _ _ _ _

theorem period (h : c ≠ 0) : (system h).data.p (whole (Space (poles c))) = 1 := by
  have hu := (system h).period_le_sdim (whole (Space (poles c)))
  rw [sdim_whole] at hu
  have hp := ((left c).variation.directSum_quotient_left (right h).variation rfl).representation.period_le
    (smooth _) (whole (Space (poles c)))
  rw [left_period] at hp
  exact le_antisymm hu hp

/-- At coordinate two the left orbit has rank zero and the right orbit
has positive rank. Hence the joint rank there is positive, but cannot
be maximal since the left rank is not maximal. -/
theorem domain (h : c ∉ bad) : (system (nonzero h)).data.a (whole (Space (poles c))) = 2 := by
  let V := (left c).variation
  let W := (right (nonzero h)).variation
  let U := V.directSum W rfl
  let Z := whole (Space (poles c))
  let x := of 2 (two_notMem h)
  have he : V.pointOrbitRank x = 0 := ((left c).rank_zero x).mpr (by rw [left_f]; exact two_exceptional)
  have hx : U.pointOrbitRank x ≠ 0 := by
    intro hx
    have ht := congrArg coord ((rank_zero h x).mp hx)
    change (2:ℂ) = 1/2 at ht
    norm_num at ht
  have hy : 0 ≤ U.pointOrbitRank x := Filtered.rank_nonneg _ _
  have hb : U.pointOrbitRank x ≤ U.data.a Z := (U.domain_isGreatest Z).2 ⟨x,mem_univ _,rfl⟩
  have hv := V.domain_le_one_low_rank (by decide) Z
  have hw := W.domain_le_one_low_rank (by decide) Z
  have hp : 1 ≤ V.data.a Z := (left_period c).symm.trans_le (V.period_le_domain Z)
  have hu : U.data.a Z ≤ V.data.a Z + W.data.a Z := V.directSum_domain_le W rfl Z
  have hn : U.pointOrbitRank x ≠ U.data.a Z := by
    intro hm
    have hf : V.pointOrbitRank x = V.data.a Z :=
      (V.directSum_quotient_left W rfl).max_of_max (smooth _) (mem_univ _) hm
    omega
  change U.data.a Z = 2
  omega

end Dilation
end
end ZilberPink.Legendre
