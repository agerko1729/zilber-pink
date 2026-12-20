import ZilberPink.PointExcessRational
import ZilberPink.PointZilberPink

/-!
# Testing large excess on a whole complex affine open
-/

namespace ZilberPink.Coordinates.PointExcess

open Set AffinePrincipal ModelObj
noncomputable section
variable {d : ℕ} {f : ℕ → ℕ}

def ComplexTest (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, HasMonodromyRanks W → 4 ≤ W.r → 0 < d → W.V.data.p (whole B.X) = d →
      ¬ Dense False W.V (whole B.X) (threshold f B W.r)

theorem ComplexTest.powers (h : ComplexTest f) (p : PrimeChart.Pol d) (hp : p ≠ 0)
    (W : WeightedVariation (obj p hp).M 0) (hm : HasMonodromyRanks W)
    (he : W.V.data.p (whole (obj p hp).X) = sdim (whole (obj p hp).X)) (n : ℕ) :
    ¬ Dense False (origin.joint _ W n).V (whole (origin.power (obj p hp) n).X) ((f (n * (d + W.r)):ℤ) + 1) := by
  let B := obj p hp
  let A := origin.power B n
  let C := obj (powerPolynomial p n) (powerPolynomial_ne_zero p hp n)
  let F : RegularIso A C := powerIso p hp n
  let P := origin.joint B W n
  let U := WeightedVariation.pullback F.inverse P
  have h₁ := iso_period F P (whole A.X) (B.ordinaryPower_immersive W he n)
  have hc := F.regular.imageClosure_whole F.map.surjective.denseRange
  rw [hc] at h₁
  have ht : threshold f C U.r = (f (n * (d + W.r)):ℤ) + 1 := power_threshold f p hp W n
  intro hd
  have hd' : Dense False U.V (F.regular.imageClosure (whole A.X)) (threshold f C U.r) :=
    ht.symm ▸ iso_dense_of F P _ hd False.elim
  rw [hc] at hd'
  obtain ⟨hr,hp',_⟩ := (hd'.mono (show 1 ≤ threshold f C U.r by unfold threshold;omega)).ranks
  have hdim : sdim (whole C.X) = (↑(d*n):ℤ) := dimension _ _
  rw [hdim] at hp'
  exact h _ _ _ U (isomorphic_power W hm n F) hr (by omega) (h₁.trans hdim) hd'

private theorem of_not_dense {A : ModelObj} {r : ℕ} (V : Variation A.M r) (h : ¬ Dense False V (whole A.X) 1) :
    V.OpenPointBound := by
  obtain ⟨x,_,hx⟩ := not_subset.mp h
  refine ⟨_,isClosed_closure.isOpen_compl,⟨x,hx⟩,fun y hy => ?_⟩
  by_contra! he
  exact hy (subset_closure ⟨mem_univ _,False.elim,by rw [Variation.source_defect_sdim];omega⟩)

theorem ComplexTest.points (h : ComplexTest f) (hf : SmallOnRays f) : AffineSinglePointBound := by
  intro d p hp B V z _ _ _ _ hV _
  obtain ⟨D⟩ := V.V.exists_monodromySplit_smooth B.smooth z
  let W := D.moving.weighted
  let C := D.fixed.weighted
  have hw : W.V.data.p (whole B.X) = sdim (whole B.X) :=
    (congrFun D.moving_period _).trans (hV.trans (dimension _ _).symm)
  obtain ⟨n,hg⟩ := hf (d + W.r) (C.V.pointOrbitRank z).toNat
  apply of_not_dense
  intro hd
  have ht := dense_power W C (whole B.X) False.elim z D.zero (hd.orbit D.orbit) n
  rw [power_whole] at ht
  apply h.powers p hp W ⟨z,D.fullLie,D.moving_rank_at,D.noMonodromyInvariants⟩ hw n
  exact ht.mono (by omega)

theorem analyticZilberPink_iff (hf : SmallOnRays f) : AnalyticZilberPink ↔ ComplexTest f := by
  refine ⟨?_,fun h => analyticZilberPink_iff_points.mpr (h.points hf)⟩
  intro h _ _ _ B W _ _ _ _ hd
  have hZ := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
  apply not_dense_of_finite (Y:=whole B.X) (arith:=False) ((zilberPink_iff_numerical_nondensity.mp hZ).finiteOptima B W.V)
  exact hd.mono (by unfold threshold;omega)

end
end ZilberPink.Coordinates.PointExcess
