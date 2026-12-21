import ZilberPink.BKUReturnSweepStep
import ZilberPink.BKUReturnPointTransfer
import ZilberPink.BKUReturnFinite
import ZilberPink.BFList

/-!
# A point criterion for all small-domain sums

The finiteness conclusion includes arbitrary period-zero
summands. The whole-base point test uses only weight-zero
systems obtained from individually filling small domains.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set ModelObj WeightedVariation MovingField
noncomputable section
variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {w : ℤ}

def JointTest : Prop :=
  ∀ (B : ModelObj) (_ : B.M.StableOverAlgebraics) (w : ℤ) (L : List (WeightedVariation B.M w)),
    (∀ T ∈ L, T.V.data.a (whole B.X) ≤ 1 ∨ T.V.data.p (whole B.X) = 0) → B.ArithmeticJointFinite (sum L)

theorem Origin.small {hb : B.M.StableOverAlgebraics} {U : WeightedVariation B.M w} (h : Origin hb U) :
    U.V.data.a (whole B.X) ≤ 1 := by
  obtain ⟨A,_,V,_,hd,f,hf,_,rfl⟩ := h
  exact ((V.V.pullback_ranks hf A.smooth _).2.trans_le (V.V.domain_mono (le_whole _))).trans hd

private theorem accepts_plus {U V : WeightedVariation B.M 0} (hU : origins.accepts hb U)
    (hV : origins.accepts hb V) : origins.accepts hb (U.plus V) := by
  obtain ⟨L,hL,rfl⟩ := hU
  obtain ⟨K,hK,rfl⟩ := hV
  exact ⟨L ++ K,fun _ h => (List.mem_append.mp h).elim (hL _) (hK _),(sum_append ..).symm⟩

private theorem accepts_sum (L : List (WeightedVariation B.M 0)) (h : ∀ U ∈ L, origins.accepts hb U) :
    origins.accepts hb (sum L) := by
  induction L with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons U L ih =>
    exact accepts_plus hb (h U (List.mem_cons_self ..)) (ih fun V hv => h V (List.mem_cons_of_mem _ hv))

theorem joint_of_origin_points (h : origins.PointTest) (L : List (WeightedVariation B.M w))
    (hL : ∀ U ∈ L, Origin hb U) : B.ArithmeticJointFinite (sum L) := by
  let K := L.map adjoint
  have hK : ∀ U ∈ K, Origin hb U := by
    intro U hu
    obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hu
    exact (hL V hV).adjoint
  apply (joint_adjoint_iff hb L).mpr
  apply (PairDrop.powers_iff _ hb (origin_square hb K hK)).mpr
  intro n
  let hs := origin.power_stable B origin_stable hb n
  apply h.competitors (hb := hs)
  apply accepts_sum hs
  intro U hU
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hU
  exact origins.pull hs hb (origin.slot_regular B n i)
    (fun σ x => origin.slot_act B origin_stable hb n σ i x) _ ⟨K,hK,rfl⟩

theorem Separated.joint_of_points {hb : B.M.StableOverAlgebraics} {W : WeightedVariation B.M w}
    (hW : Separated hb W) (h : origins.PointTest) : B.ArithmeticJointFinite W := by
  obtain ⟨L,C,hL,hC,_,hW⟩ := hW
  exact B.arithmeticJointFinite_of_representation hb _ _ hW
    (B.arithmeticJointFinite_plus_fixed hb _ C hC (joint_of_origin_points hb h L hL))

theorem jointTest_iff_origin_points : JointTest ↔ origins.PointTest := by
  constructor
  · rintro h A ha _ ⟨L,hL,rfl⟩
    have ho := finite_of_joint ha (h A ha _ L (fun U hu => .inl (hL U hu).small))
    exact (Variation.boundsDrops_of_finite (ho _ (whole A.X).isClosed)).arithmeticPoints
  exact fun h A ha _ L hL => (Separated.of_small ha L hL).joint_of_points h

end
end ZilberPink.Coordinates.RankOneProducts
