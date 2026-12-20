import ZilberPink.MatchGenerated
import ZilberPink.JointDominanceMinimal

/-!
# Joining comparisons of moving adjoints across a list of variations
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

open SpinSweep MovingField

variable {U T : WeightedVariation A.M w} {E : WeightedVariation B.M 0} {r : ℕ}

private theorem shuffle (A C U D : WeightedVariation B.M 0) :
    ((A.plus C).plus (U.plus D)).V.LocalHodgeRepresentation ((A.plus U).plus (C.plus D)).V := by
  have hl := left (A.plus C) (U.plus D)
  have hr := right (A.plus C) (U.plus D)
  exact representation_pair (representation_pair (hl.trans (left A C)) (hr.trans (left U D)))
    (representation_pair (hl.trans (right A C)) (hr.trans (right U D)))

theorem MovingMatch.plus (h : MovingMatch U.V E) (k : MovingMatch T.V E) :
    MovingMatch (U.plus T).V E := by
  obtain ⟨x,D,hD⟩ := h
  obtain ⟨y,G,hG⟩ := k
  let S := D.moving.weighted
  let F := D.fixed.weighted
  let R := G.moving.weighted
  let C := G.fixed.weighted
  have he : Preserves (U.plus T) ((S.plus R).plus (F.plus C)) :=
    ((Preserves.joint (U:=U) D).plus (Preserves.joint (U:=T) G)).trans
      (Preserves.of_both (shuffle S F R C) (shuffle S R F C))
  have hz : (F.plus C).V.data.p (whole A.X) = 0 := by
    rw [period_plus_fixed F C G.zero]
    exact D.zero
  obtain ⟨H⟩ := (U.plus T).V.exists_monodromySplit_smooth A.smooth x
  exact ⟨x,H,of_split he hz (hD.plus hG) (.refl _) H⟩

theorem MovingMatch.of_fixed {V : Variation A.M r} (hp : V.data.p (whole A.X) = 0) : MovingMatch V E := by
  let z := Classical.arbitrary A.X
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth z
  have he : D.s = 0 := D.rank_eq.trans (V.monodromyDimension_zero_of_period_zero (A:=A) z hp)
  refine ⟨z,D,fun x => ?_⟩
  let S := D.moving.weighted
  let t := Classical.arbitrary (origin.power B 0).X
  let R := WeightedVariation.pullback (A.M.regular_const (origin.power B 0).M t) (origin.joint B E 0)
  have hh : S.V.pointOrbitRank x = 0 := by
    apply Filtered.rank_eq_zero_of_le
    intro X _
    have hn : X = 0 := by
      ext i _
      exact Fin.elim0 (Fin.cast he i)
    rw [hn]
    exact Submodule.zero_mem _
  have hb := gap_bounds S R x
  refine ⟨0,t,?_⟩
  change (S.plus R).V.pointOrbitRank x = R.V.pointOrbitRank x
  unfold gap at hb
  omega

theorem MovingMatch.sum (L : List (WeightedVariation A.M w)) (h : ∀ U ∈ L, MovingMatch U.V E) :
    MovingMatch (WeightedVariation.sum L).V E := by
  induction L with
  | nil => exact of_fixed (V:=(empty A.M w).V) rfl
  | cons U L ih => exact (h U (List.mem_cons_self ..)).plus (ih (fun T ht => h T (List.mem_cons_of_mem _ ht)))

end ShortPower
end
end ZilberPink.Coordinates
