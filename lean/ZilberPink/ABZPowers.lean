import ZilberPink.ABZArithmetic
import ZilberPink.AAWParameter

/-!
# Removing the parameter variety

The ordinary power is written with a single point
as its first factor to reuse the joint system.
-/

namespace ZilberPink.Coordinates.ModelObj

noncomputable section

abbrev origin : ModelObj := Ambient.obj 1 (by decide)

theorem origin_stable : origin.M.StableOverAlgebraics := Ambient.stable 1

instance : Subsingleton origin.X := by
  let M : ProjectiveModel origin.X 1 := origin.M
  have h (x : origin.X) : M.rep x 0 ≠ 0 := by
    obtain ⟨j,hj⟩ := Segre.exists_nonzero (M.nonzero x)
    rwa [Subsingleton.elim j 0] at hj
  refine ⟨fun x y => ProjectiveModel.eq_of_chart_eq (h x) (h y) ?_⟩
  funext j
  rw [Subsingleton.elim j 0]
  exact (div_self (h x)).trans (div_self (h y)).symm

variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w) (hB : B.M.StableOverAlgebraics)

/-- Only arithmetic closed inputs on the ordinary external powers are tested. -/
def OrdinaryPowerFinite : Prop := ∀ i : ℕ, (origin.joint B W i).V.ArithmeticOptimaFinite

include hB

theorem arithmeticJointFinite_iff_powers : B.ArithmeticJointFinite W ↔ B.OrdinaryPowerFinite W := by
  refine ⟨fun h => h origin origin_stable,?_⟩
  intro h D hD i
  let S := D.power B i
  let t := Classical.arbitrary origin.X
  have hc := S.M.regular_const origin.M t
  have hf := D.slot_regular B i
  have hm := S.regular_powerMap origin B hc hf
  have hS := D.power_stable B hD hB i
  have hT := origin.power_stable B origin_stable hB i
  have hj := (h i).pullback hm (origin.power B i).smooth hS hT
    (fun σ => S.powerMap_act origin B hS origin_stable hB σ
      (fun _ => Subsingleton.elim _ _) (D.slot_act B hD hB i σ))
  change (WeightedVariation.pullback hm (origin.joint B W i)).V.ArithmeticOptimaFinite at hj
  rw [S.pullback_joint_powerMap origin B W hc hf,List.ofFn_eq_map] at hj
  exact hj

theorem ordinaryPowerFinite_iff_complex : B.OrdinaryPowerFinite W ↔ ∀ i, (origin.joint B W i).V.FiniteOptima :=
  ⟨fun h i => ((B.arithmeticJointFinite_iff_powers W hB).mpr h).joint hB origin_stable i,
   fun h i A hA => h i A ((origin.power B i).M.isClosed_of_described
     (Chow.described_of_definedOverAlgebraics ((origin.power B i).M.coordinates_pos
       (Classical.arbitrary (origin.power B i).X)) hA))⟩

end
end ZilberPink.Coordinates.ModelObj
