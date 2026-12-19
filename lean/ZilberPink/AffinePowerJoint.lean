import ZilberPink.AffinePowerPeriod
import ZilberPink.AffinePowerMonodromy
import ZilberPink.AffinePowerPrincipal
import ZilberPink.EllipticFactorDimension

/-!
# Period and monodromy ranks on ordered powers
-/

namespace ZilberPink.Coordinates.ModelObj

open Set
noncomputable section

variable (D B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

theorem joint_monodromyDimension_eq_rank (h : ∀ x, W.V.monodromyDimension x = W.r)
    (k : ℕ) (x : (D.power B k).X) : (D.joint B W k).V.monodromyDimension x = (D.joint B W k).r := by
  induction k with
  | zero =>
    change (emptyVariation D.M w).monodromyDimension x = 0
    apply Submodule.finrank_eq_zero.mpr
    apply bot_unique
    exact fun X _ => Subsingleton.elim X 0
  | succ k ih =>
    rw [joint_succ]
    let J := D.joint B W k
    change (J.V.productSum W.V (W.weight.trans J.weight.symm)).monodromyDimension x = W.r + J.r
    rw [Variation.productSum_monodromyDimension,h,show J.V.monodromyDimension x.fst = J.r from ih x.fst]

theorem joint_period (k : ℕ) : (D.joint B W k).V.data.p (whole (D.power B k).X) =
    (k : ℤ) * W.V.data.p (whole B.X) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    rfl
  | succ k ih =>
    rw [joint_succ]
    let J := D.joint B W k
    change (J.V.productSum W.V (W.weight.trans J.weight.symm)).data.p (whole ((D.power B k).M.Product B.M)) = _
    rw [Variation.productSum_period,show J.V.data.p (whole (D.power B k).X) = _ from ih]
    push_cast
    ring

theorem origin_dimension : sdim (whole origin.X) = 0 :=
  AffinePrincipal.originIso.dimension.trans (AffinePrincipal.dimension _ _)

theorem ordinaryPower_immersive (h : W.V.data.p (whole B.X) = sdim (whole B.X)) (k : ℕ) :
    (origin.joint B W k).V.data.p (whole (origin.power B k).X) = sdim (whole (origin.power B k).X) := by
  rw [joint_period,h,dim_power,origin_dimension,zero_add]

end
end ZilberPink.Coordinates.ModelObj
