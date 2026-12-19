import ZilberPink.AADLists
import ZilberPink.MRMoving
import ZilberPink.MRTrace
import ZilberPink.EAClasses
import ZilberPink.TRArithmetic
import ZilberPink.TSArithmetic

/-!
# Arithmetic optimality tests depend only on the loop character

First compare endomorphism variations, so the weights need
not agree. Recover the moving summand from the loop matrices
of the other system. Finitely many frozen slots eliminate
the period-zero summand. The tests must allow all powers.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set WeightedVariation

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) {k l : ℤ}
    (W : WeightedVariation B.M k) (W' : WeightedVariation B.M l)

include hB

theorem finiteOptima_of_pullback_traces (h : B.ArithmeticJointFinite W) (D : ModelObj) {r : ℕ}
    (V : Variation D.M r) (L : List (WeightedVariation D.M k))
    (hL : ∀ U ∈ L, ∃ (f : D.X → B.X) (hf : D.M.RegularInCharts B.M f), pullback hf W = U)
    (he : (sum L).V.EqualLoopTraces V) : V.FiniteOptima := by
  let T := (sum L).V
  let z := Classical.arbitrary D.X
  obtain ⟨A⟩ := V.endomorphisms.exists_monodromySplit_smooth D.smooth z
  obtain ⟨F,hF⟩ := T.endomorphisms.exists_loopMap_of_trace V.endomorphisms z D.smooth (he.endomorphisms z)
  have hq := T.representation_endomorphisms.trans (hF.moving_representation rfl A)
  apply V.endomorphisms_finiteOptima.mp
  apply A.finiteOptima_iff.mp
  exact D.finiteOptima_plus_of_representation_pullbacks B W A.moving.weighted A.fixed.weighted L hL hq A.zero hB h

theorem arithmeticJointFinite_of_equalLoopTraces (he : W.V.EqualLoopTraces W'.V)
    (h : B.ArithmeticJointFinite W) : B.ArithmeticJointFinite W' := by
  apply (B.arithmeticJointFinite_iff_ofFn W' hB).mpr
  intro D i f hf
  let L := List.ofFn (fun j => pullback (hf j) W)
  have hL : ∀ U ∈ L, ∃ (g : D.X → B.X) (hg : D.M.RegularInCharts B.M g), pullback hg W = U := by
    intro U hU
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hU
    exact ⟨f j,hf j,hj⟩
  exact B.finiteOptima_of_pullback_traces hB W h D _ L hL (equalLoopTraces_ofFn he hf)

theorem arithmeticJointFinite_iff_of_equalLoopTraces (he : W.V.EqualLoopTraces W'.V) :
    B.ArithmeticJointFinite W ↔ B.ArithmeticJointFinite W' :=
  ⟨B.arithmeticJointFinite_of_equalLoopTraces hB W W' he,B.arithmeticJointFinite_of_equalLoopTraces hB W' W he.symm⟩

variable {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ B.M.Points) (w : Y)

theorem arithmeticJointFinite_iff_of_pointedCharacter (he : W.V.pointedCharacter e w = W'.V.pointedCharacter e w) :
    B.ArithmeticJointFinite W ↔ B.ArithmeticJointFinite W' :=
  B.arithmeticJointFinite_iff_of_equalLoopTraces hB W W' (W.V.equalLoopTraces_of_pointed W'.V e w he)

theorem arithmeticListFinite_iff_of_pointedCharacter (L K : List (PureSlot B.M))
    (he : List.Forall₂ (fun U T => U.V.pointedCharacter e w = T.V.pointedCharacter e w) L K) :
    B.ArithmeticListFinite L ↔ B.ArithmeticListFinite K := by
  have h : List.Forall₂ (fun U T => U.V.EqualLoopTraces T.V) L K := by
    induction he with
    | nil => exact .nil
    | cons h _ ih => exact .cons (Variation.equalLoopTraces_of_pointed _ _ e w h) ih
  rw [B.arithmeticListFinite_iff L,B.arithmeticListFinite_iff K]
  exact B.arithmeticJointFinite_iff_of_equalLoopTraces hB _ _ (PureSlot.equalLoopTraces_endSum h)

end ZilberPink.Coordinates.ModelObj
