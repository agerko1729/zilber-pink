import ZilberPink.IrredFactorsEnvelope

/-!
# Two tests on short lists of irreducible factors imply the rational point bound
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

open Function Set Filter
open scoped Topology
noncomputable section

open WeightedVariation SpinSweep
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

open AffinePrincipal PointExcess ModelObj

variable {d : ℕ}

theorem powers (h : EnvelopeTest) (ht : RationalSweep.ArithmeticTest) (q : RationalPolynomial d) (hq : q ≠ 0)
    (W : WeightedVariation (obj (rationalMap d q) (rationalMap_ne hq)).M 0) (hm : HasMonodromyRanks W)
    (Y : Subvariety (obj (rationalMap d q) (rationalMap_ne hq)).X) :
    ∃ c : ℕ, ∀ n, ¬ PointExcess.Dense False (origin.joint _ W n).V (power Y n) (1+(c:ℤ)) := by
  let p := rationalMap d q
  have hp : p ≠ 0 := rationalMap_ne hq
  let B := obj p hp
  have hb : B.M.StableOverAlgebraics := stable p (rationalMap_algebraic q) hp
  obtain ⟨c,hc⟩ := OwnEnvelope.gain_power hb Y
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
  have hg : cutoff (B:=C) hC Z ≤ 1+(c:ℤ) := by
    have hh := (F.regular.dimension_gain_envelope ha hC hF (power Y n)).trans (hc n)
    unfold cutoff
    exact add_le_add_right hh _
  exact on_principal h ht _ _ _ (rationalPower_ne_zero q hq n) (map_rationalPower q n)
    hC U (isomorphic_power W hm n F) Z ((iso_dense F ha hC hF P _ hd).mono hg)

theorem rational_iff : RationalPointTest ↔ ArithmeticTest ∧ EnvelopeTest := by
  refine ⟨fun h => ⟨arithmetic_iff.mp (RationalSweep.rationalPointTest_iff_loss.mp h).1,envelope_of_points h⟩,?_⟩
  rintro ⟨ht,h⟩
  apply (PointExcess.rationalPointTest_iff (smallOnRays_const 0)).mpr
  intro d q hq B V z _ _ _ _ _ _ _ Y _ hd
  obtain ⟨D⟩ := V.V.exists_monodromySplit_smooth B.smooth z
  let W := D.moving.weighted
  let C := D.fixed.weighted
  obtain ⟨c,hc⟩ := powers h (arithmetic_iff.mpr ht) q hq W ⟨z,D.fullLie,D.moving_rank_at,D.noMonodromyInvariants⟩ Y
  let n := 1 + c + (C.V.pointOrbitRank z).toNat
  have hh : PointExcess.Dense False (W.plus C).V Y 1 := hd.orbit D.orbit
  exact hc n ((dense_power W C Y False.elim z D.zero hh n).mono (by unfold n;omega))

end
end ZilberPink.Coordinates.IrreducibleFactors
