import ZilberPink.TRArithmetic

/-!
# Arithmetic tests after adjoining a period-zero summand

A single frozen fiber represents all the pulled-back copies
of the fixed summand. The minimal-axis reduction can thus
be applied after taking any list of simultaneous pullbacks.
-/

namespace ZilberPink.Coordinates.ModelObj

open WeightedVariation

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) {w : ℤ} (V C : WeightedVariation B.M w)

include hB in
theorem arithmeticJointFinite_plus_fixed (hp : C.V.data.p (whole B.X) = 0) (h : B.ArithmeticJointFinite V) :
    B.ArithmeticJointFinite (V.plus C) := by
  apply (B.arithmeticJointFinite_iff_ofFn _ hB).mpr
  intro D i f hf
  let z := Classical.arbitrary B.X
  let K := pullback (D.M.regular_const B.M z) C
  let L := List.ofFn (fun j => pullback (hf j) V)
  let S := sum L
  have hL : ∀ U ∈ L, ∃ (g : D.X → B.X) (hg : D.M.RegularInCharts B.M g), pullback hg V = U := by
    intro U hU
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hU
    exact ⟨f j,hf j,hj⟩
  have hk : K.V.data.p (whole D.X) = 0 := by
    change (maxRank _ (K.V.periodTest _) : ℤ) = 0
    rw [period_zero_of_fixed_flags _ _ (fun _ _ _ _ _ _ _ _ => rfl),Nat.cast_zero]
  have ha : (S.plus K).V.FiniteOptima :=
    D.finiteOptima_plus_of_representation_pullbacks B V S K L hL (.refl S.V) hk hB h
  have hr (j : Fin i) : S.V.LocalHodgeRepresentation (pullback (hf j) V).V := by
    let W := pullback (hf j) V
    have hl : [W].Sublist L := List.singleton_sublist.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact (quotient_of_sublist hl).representation.trans
      (W.V.directSum_quotient_left (empty D.M w).V W.weight).representation
  have hc (j : Fin i) : K.V.LocalHodgeRepresentation (pullback (hf j) C).V :=
    (C.freeze_quotient_of_period_zero B.smooth hp z).representation.pullback (hf j)
  have hh : (S.plus K).V.LocalHodgeRepresentation (sum (List.ofFn (fun j => pullback (hf j) (V.plus C)))).V := by
    apply representation_sum
    intro U hU
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hU
    exact representation_plus (hr j) (hc j)
  exact hh.finiteOptima D.smooth ha

end ZilberPink.Coordinates.ModelObj
