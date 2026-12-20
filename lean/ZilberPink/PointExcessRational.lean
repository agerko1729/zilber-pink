import ZilberPink.PointExcessThreshold
import ZilberPink.PointExcessPower
import ZilberPink.PointExcessIso

/-!
# Applying the moving test to a rational affine power
-/

namespace ZilberPink.Coordinates.PointExcess

open Set AffinePrincipal ModelObj
noncomputable section
variable {arith : Prop} {f : ℕ → ℕ} (h : Test arith f) {d : ℕ}

def HasMonodromyRanks {A : ModelObj} (W : WeightedVariation A.M 0) : Prop :=
  ∃ x, W.V.FullMonodromyLie A.smooth x ∧ (∀ y, W.V.monodromyDimension y = W.r) ∧ W.V.NoMonodromyInvariants x

theorem isomorphic_power {B C : ModelObj} (W : WeightedVariation B.M 0) (hW : HasMonodromyRanks W)
    (n : ℕ) (F : RegularIso (origin.power B n) C) : HasMonodromyRanks (WeightedVariation.pullback F.inverse (origin.joint B W n)) := by
  obtain ⟨z,hF,hR,hI⟩ := hW
  let A := origin.power B n
  let P := origin.joint B W n
  obtain ⟨x,hx⟩ := origin.joint_noMonodromyInvariants B W hI n
  let y := F.map x
  refine ⟨y,?_,?_,?_⟩
  · exact (P.V.pullback_fullMonodromyLie_iff F.inverse A.smooth C.smooth F.map.symm.surjective
      F.symm.covering F.symm.finite y).mpr (origin.joint_fullMonodromyLie B W hF n _)
  · intro v
    change (P.V.pullback F.inverse).monodromyDimension v = P.r
    rw [Variation.monodromyDimension,P.V.pullback_monodromy_lie F.inverse F.symm.covering F.symm.finite]
    exact origin.joint_monodromyDimension_eq_rank B W hR n _
  change (P.V.pullback F.inverse).NoMonodromyInvariants (F.map x)
  rw [Variation.NoMonodromyInvariants,P.V.pullback_monodromy_lie F.inverse F.symm.covering F.symm.finite,
    F.map.symm_apply_apply]
  exact hx

theorem power_threshold (f : ℕ → ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0)
    (W : WeightedVariation (obj p hp).M 0) (n : ℕ) :
    threshold f (obj (powerPolynomial p n) (powerPolynomial_ne_zero p hp n)) (origin.joint (obj p hp) W n).r =
      (f (n * (d + W.r)):ℤ) + 1 := by
  unfold threshold
  rw [dimension,Int.toNat_natCast,power_rank,Nat.mul_add,Nat.mul_comm d n]

include h in
private theorem on_principal {p : PrimeChart.Pol d} {hp : p ≠ 0} {q : RationalPolynomial d} (hq : q ≠ 0)
    (he : rationalMap d q = p) (W : WeightedVariation (obj p hp).M 0) (z : (obj p hp).X)
    (hF : W.V.FullMonodromyLie (obj p hp).smooth z) (hR : ∀ x, W.V.monodromyDimension x = W.r)
    (hI : W.V.NoMonodromyInvariants z) (Y : Subvariety (obj p hp).X) (hY : Input arith W.V Y) :
    ¬ Dense arith W.V Y (threshold f (obj p hp) W.r) := by
  subst p
  intro hd
  have hl : 1 ≤ threshold f (obj _ hp) W.r := by unfold threshold;omega
  obtain ⟨hr,hp',ha⟩ := (hd.mono hl).ranks
  have hp'' := hY.1.symm ▸ hp'
  rw [dimension] at hp'
  exact h d q hq W z hF hR hI hr ha (by omega) hp'' Y hY hd

include h in
theorem Test.powers (q : RationalPolynomial d) (hq : q ≠ 0)
    (W : WeightedVariation (obj (rationalMap d q) (rationalMap_ne hq)).M 0)
    {z : (obj (rationalMap d q) (rationalMap_ne hq)).X}
    (hF : W.V.FullMonodromyLie (obj (rationalMap d q) (rationalMap_ne hq)).smooth z)
    (hR : ∀ x, W.V.monodromyDimension x = W.r) (hI : W.V.NoMonodromyInvariants z)
    {Y : Subvariety (obj (rationalMap d q) (rationalMap_ne hq)).X} (hY : Input arith W.V Y) (n : ℕ) :
    ¬ Dense arith (origin.joint _ W n).V (power Y n) ((f (n * (d + W.r)):ℤ) + 1) := by
  let p := rationalMap d q
  have hp : p ≠ 0 := rationalMap_ne hq
  let B := obj p hp
  let A := origin.power B n
  let C := obj (powerPolynomial p n) (powerPolynomial_ne_zero p hp n)
  let F : RegularIso A C := powerIso p hp n
  let P := origin.joint B W n
  let U := WeightedVariation.pullback F.inverse P
  let Z := F.regular.imageClosure (power Y n)
  have hb : B.M.StableOverAlgebraics := stable p (rationalMap_algebraic q) hp
  have ha : A.M.StableOverAlgebraics := origin.power_stable B origin_stable hb n
  have hc : C.M.StableOverAlgebraics := stable _ (algebraic_rationalPower q n) _
  have hZ : Input arith U.V Z := by
    have h₁ := iso_period F P (whole A.X) (B.ordinaryPower_immersive W hY.1 n)
    rw [F.regular.imageClosure_whole F.map.surjective.denseRange] at h₁
    refine ⟨h₁,iso_period F P _ (power_period W Y hY.2.1 n),fun ht => ?_⟩
    change F.regular.imageClosure (power Y n) = _
    rw [hY.2.2 ht,power_whole,F.regular.imageClosure_whole F.map.surjective.denseRange]
  have he : threshold f C U.r = (f (n * (d + W.r)):ℤ) + 1 := power_threshold f p hp W n
  obtain ⟨y,h₁,h₂,h₃⟩ := isomorphic_power W ⟨z,hF,hR,hI⟩ n F
  intro hd
  have hd' : Dense arith U.V Z (threshold f C U.r) :=
    he.symm ▸ iso_dense F ha hc (powerIso_act p hp hb n hc) P _ hd
  exact on_principal h (rationalPower_ne_zero q hq n) (map_rationalPower q n) U y h₁ h₂ h₃ Z hZ hd'

end
end ZilberPink.Coordinates.PointExcess
