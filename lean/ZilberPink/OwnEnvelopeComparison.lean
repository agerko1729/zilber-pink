import ZilberPink.OwnEnvelopeDimension
import ZilberPink.OwnEnvelopeDrops
import ZilberPink.PointExcessTest

/-!
# Reducing comparison to a point and its arithmetic envelope

One input is raised to ordinary powers. Its field of
definition costs at most a fixed number of dimensions
as the number of slots grows.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set ModelObj AffinePrincipal PointExcess
noncomputable section
variable {f : ℕ → ℕ} (h : CMSweep.MovingComparison (OwnEnvelope.NonDense f))
    (ht : RationalSweep.ArithmeticTest) {d : ℕ}

include h ht in
private theorem on_principal (p : PrimeChart.Pol d) (hp : p ≠ 0) (q : RationalPolynomial d)
    (hq : q ≠ 0) (he : rationalMap d q = p) (hb : (obj p hp).M.StableOverAlgebraics)
    (W : WeightedVariation (obj p hp).M 0) (hm : HasMonodromyRanks W)
    (Y : Subvariety (obj p hp).X) (hY : Input False W.V Y) {c : ℕ}
    (hc : sdim (hb.envelope Y) - sdim Y ≤ (c:ℤ)) :
    ¬ PointExcess.Dense False W.V Y (threshold f (obj p hp) W.r + c) := by
  subst p
  intro hd
  obtain ⟨z,hF,hR,hI⟩ := hm
  have hl : 1 ≤ threshold f (obj _ hp) W.r + c := by unfold threshold;omega
  obtain ⟨hr,hp',ha⟩ := (hd.mono hl).ranks
  have hp'' := hY.1.symm ▸ hp'
  rw [dimension] at hp'
  apply h d q hq W z hF hR hI hr ha (by omega) hp'' Y hY
  exact dense_of_gain hb W.V Y hc (ht.drops hb W.V _ (hb.envelope_defined Y)) hd

include h ht in
theorem powers (q : RationalPolynomial d) (hq : q ≠ 0)
    (W : WeightedVariation (obj (rationalMap d q) (rationalMap_ne hq)).M 0) (hm : HasMonodromyRanks W)
    {Y : Subvariety (obj (rationalMap d q) (rationalMap_ne hq)).X} (hY : Input False W.V Y) :
    ∃ c : ℕ, ∀ n, ¬ PointExcess.Dense False (origin.joint _ W n).V (power Y n)
      ((f (n * (d + W.r)):ℤ) + 1 + c) := by
  let p := rationalMap d q
  have hp : p ≠ 0 := rationalMap_ne hq
  let B := obj p hp
  have hb : B.M.StableOverAlgebraics := stable p (rationalMap_algebraic q) hp
  obtain ⟨c,hc⟩ := gain_power hb Y
  refine ⟨c,fun n hd => ?_⟩
  let A := origin.power B n
  let C := obj (powerPolynomial p n) (powerPolynomial_ne_zero p hp n)
  let F : RegularIso A C := powerIso p hp n
  let P := origin.joint B W n
  let U := WeightedVariation.pullback F.inverse P
  let Z := F.regular.imageClosure (power Y n)
  have ha : A.M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
  have hC : C.M.StableOverAlgebraics := stable _ (algebraic_rationalPower q n) _
  have hF := powerIso_act p hp hb n hC
  have hZ : Input False U.V Z := by
    have h₁ := iso_period F P (whole A.X) (B.ordinaryPower_immersive W hY.1 n)
    rw [F.regular.imageClosure_whole F.map.surjective.denseRange] at h₁
    exact ⟨h₁,iso_period F P _ (power_period W Y hY.2.1 n),False.elim⟩
  have hg : sdim (hC.envelope Z) - sdim Z ≤ (c:ℤ) :=
    (F.regular.dimension_gain_envelope ha hC hF (power Y n)).trans (hc n)
  have he : threshold f C U.r = (f (n * (d + W.r)):ℤ) + 1 := power_threshold f p hp W n
  have hh : PointExcess.Dense False U.V Z (threshold f C U.r + c) := by
    rw [he]
    exact iso_dense F ha hC hF P _ hd
  exact on_principal h ht _ _ _ (rationalPower_ne_zero q hq n) (map_rationalPower q n)
    hC U (isomorphic_power W hm n F) Z hZ hg hh

include h ht in
theorem rationalPointTest (hf : SmallOnRays f) : RationalPointTest := by
  apply (PointExcess.rationalPointTest_iff (smallOnRays_const 0)).mpr
  intro d q hq B V z _ _ _ _ _ _ _ Y hy hd
  obtain ⟨D⟩ := V.V.exists_monodromySplit_smooth B.smooth z
  let W := D.moving.weighted
  let C := D.fixed.weighted
  have hY : Input False W.V Y :=
    ⟨(congrFun D.moving_period _).trans hy.1,(congrFun D.moving_period _).trans hy.2.1,False.elim⟩
  obtain ⟨c,hc⟩ := powers h ht q hq W ⟨z,D.fullLie,D.moving_rank_at,D.noMonodromyInvariants⟩ hY
  obtain ⟨n,hn⟩ := hf (d + W.r) (c + (C.V.pointOrbitRank z).toNat)
  have hh : PointExcess.Dense False (W.plus C).V Y 1 := hd.orbit D.orbit
  exact hc n ((dense_power W C Y False.elim z D.zero hh n).mono (by omega))

theorem rationalPointTest_iff (hf : SmallOnRays f) :
    RationalPointTest ↔ RationalSweep.ArithmeticTest ∧ CMSweep.MovingComparison (OwnEnvelope.NonDense f) := by
  refine ⟨fun hp => ⟨(RationalSweep.rationalPointTest_iff_loss.mp hp).1,?_⟩,
    fun hp => rationalPointTest hp.2 hp.1 hf⟩
  intro _ q hq _ W _ _ _ _ _ _ _ _
  exact OwnEnvelope.not_dense_of_finite _ W.V f (hp.finiteOptima q hq W.V)

end
end ZilberPink.Coordinates.OwnEnvelope
