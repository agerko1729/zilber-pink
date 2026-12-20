import ZilberPink.GradingOrbitPair
import ZilberPink.SpinGraphCover
import ZilberPink.PairGainBound
import ZilberPink.JointGrowthPeriod

/-!
# On any moving variation the self-matches have a countable proper algebraic cover
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace WeightedVariation
open JointGrowth
variable {A : ModelObj} {w : ℤ} (W : WeightedVariation A.M w)

theorem exists_not_orbitMatch (hp : 0 < W.V.data.p (whole A.X)) :
    ∃ x y, ¬ W.OrbitMatch W x y := by
  obtain ⟨⟨x,hx,he⟩,hn⟩ := W.V.domain_isGreatest (whole A.X)
  obtain ⟨y,hy,hg⟩ := (pair_max W (whole A.X) hx).1
  have hd := period_le_slope W (whole A.X)
  have hh := hn ⟨y,hy,rfl⟩
  rw [gain_pair] at hg
  refine ⟨x,y,fun h => ?_⟩
  change ((W.freeze x).plus W).V.pointOrbitRank y = W.V.pointOrbitRank y at h
  omega

theorem countable_selfMatch (hp : 0 < W.V.data.p (whole A.X)) :
    ∃ S : Set (Subvariety (A.product A).X), S.Countable ∧ whole (A.product A).X ∉ S ∧
      ∀ u v, W.OrbitMatch W u v → (⟨u,v⟩ : (A.product A).X) ∈ locus S := by
  let D := A.product A
  let J := (W.externalPair W).V
  let P : WeightedVariation D.M w := pullback (A.M.regular_fst A.M) W
  let Q : WeightedVariation D.M w := pullback (A.M.regular_snd A.M) W
  let H := {C ∈ J.data.special | J.data.a C = Q.V.data.a C}
  have hc : H.Countable := (J.countable_special_smooth D.smooth (J.closedTransported D.smooth)).mono
    (fun _ h => h.1)
  have hq : J.LocalHodgeRepresentation Q.V :=
    (P.V.directSum_quotient_right Q.V (P.weight.trans Q.weight.symm)).representation
  refine ⟨H,hc,?_,fun u v he => ?_⟩
  · intro h
    obtain ⟨x,y,hn⟩ := W.exists_not_orbitMatch hp
    exact hn ((hq.orbit_eq_iff_special (B:=D) ⟨x,y⟩).mpr ⟨whole D.X,h.1,mem_univ _,h.2⟩)
  obtain ⟨C,hs,hm,hr⟩ := (hq.orbit_eq_iff_special (B:=D) ⟨u,v⟩).mp he
  exact mem_iUnion₂.mpr ⟨C,⟨hs,hr⟩,hm⟩

end WeightedVariation

end
end ZilberPink.Coordinates
