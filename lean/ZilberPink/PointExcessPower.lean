import ZilberPink.PointExcessProduct
import ZilberPink.AffinePowerJoint

/-!
# Period ranks and dense excess on ordinary powers
-/

namespace ZilberPink.Coordinates.PointExcess

open Set ModelObj
noncomputable section
variable {B : ModelObj} {w : ℤ} (W C : WeightedVariation B.M w) (Y : Subvariety B.X)

def power (Y : Subvariety B.X) : (n : ℕ) → Subvariety (origin.power B n).X
  | 0 => whole origin.X
  | n+1 => (origin.power B n).M.productVariety B.M (power Y n) Y

theorem power_whole (n : ℕ) : power (whole B.X) n = whole (origin.power B n).X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (origin.power B n).M.productVariety B.M _ _ = _
    rw [ih]
    exact (origin.power B n).M.productVariety_whole B.M

theorem power_period (hp : W.V.data.p Y = sdim Y) (n : ℕ) :
    (origin.joint B W n).V.data.p (power Y n) = sdim (power Y n) := by
  induction n with
  | zero =>
    change (origin.joint B W 0).V.data.p (whole (origin.power B 0).X) = sdim (whole origin.X)
    rw [origin.joint_period,origin_dimension,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [origin.joint_succ]
    let J := origin.joint B W n
    let P := (origin.power B n).M.productVariety B.M (power Y n) Y
    change (J.V.productSum W.V (W.weight.trans J.weight.symm)).data.p P = sdim P
    dsimp only [P]
    rw [Variation.productSum_period_product,(origin.power B n).M.sdim_productVariety,hp,show J.V.data.p _ = _ from ih]

theorem power_rank (n : ℕ) : (origin.joint B W n).r = n * W.r := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [origin.joint_succ]
    change W.r + (origin.joint B W n).r = _
    rw [ih,Nat.succ_mul,add_comm]

variable {arith : Prop} (hb : arith → B.M.StableOverAlgebraics) (z : B.X)

private theorem dense_origin {r : ℕ} (V : Variation origin.M r) : Dense arith V (whole origin.X) 0 := by
  intro x hx
  apply subset_closure
  have he : whole origin.X = point x := le_antisymm (fun y _ => Subsingleton.elim y x) (le_whole _)
  exact ⟨hx,fun _ => origin_stable.defined_of_mapsTo isClosed_singleton (fun _ _ _ => Subsingleton.elim ..),
    by rw [he,V.source_defect_point,sub_self]⟩

include hb in
theorem dense_shared (hd : Dense arith (W.plus (C.freeze z)).V Y 1) (n : ℕ) :
    Dense arith (W.sharedPower C z n).V (power Y n) n := by
  induction n with
  | zero => exact dense_origin _
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := W.shared_quotients C z n
    rw [Nat.cast_add,Nat.cast_one]
    exact Dense.product (fun hh => origin.power_stable B origin_stable (hb hh) n) hb ih hd h₁.representation h₂.representation

include hb in
theorem dense_power (hc : C.V.data.p (whole B.X) = 0) (hd : Dense arith (W.plus C).V Y 1) (n : ℕ) :
    Dense arith (origin.joint B W n).V (power Y n) ((n:ℤ) - C.V.pointOrbitRank z) := by
  have hq : (W.plus (C.freeze z)).V.LocalHodgeQuotient (W.plus C).V :=
    WeightedVariation.quotient_plus (Variation.LocalHodgeQuotient.refl W.V) (C.freeze_quotient_of_period_zero B.smooth hc z)
  have he := dense_shared W C Y hb z (hd.representation hq.representation) n
  let A := origin.power B n
  let J := origin.joint B W n
  let K := C.constantOn z A
  let P := power Y n
  obtain ⟨x,_,hx⟩ := (K.V.domain_isGreatest P).1
  have hk : K.V.data.a P = C.V.pointOrbitRank z :=
    hx.symm.trans (C.V.pullback_pointOrbitRank (A.M.regular_const B.M z) x)
  have h₁ : (J.plus K).V.data.a P ≤ J.V.data.a P + K.V.data.a P :=
    J.V.directSum_domain_le K.V (J.weight.trans K.weight.symm) P
  refine he.trans (closure_mono fun y hy => ⟨hy.1,hy.2.1,?_⟩)
  have h₂ := J.le_domain_plus K (point y)
  rw [J.V.domain_point,(J.plus K).V.domain_point] at h₂
  have ht : (n:ℤ) ≤ (J.plus K).V.data.e P - (J.plus K).V.pointOrbitRank y := hy.2.2
  change (n:ℤ) - C.V.pointOrbitRank z ≤ J.V.data.e P - J.V.pointOrbitRank y
  rw [Variation.source_defect_sdim] at ht ⊢
  omega

end
end ZilberPink.Coordinates.PointExcess
