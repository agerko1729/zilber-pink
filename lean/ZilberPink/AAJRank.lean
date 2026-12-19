import ZilberPink.AAJPair
import ZilberPink.TRArithmetic

/-!
# Comparing all arithmetic tests by simultaneous rank preservation

One direction holds for any local Hodge representation.
Pointwise equality of orbit ranks gives the converse.
-/

namespace ZilberPink.Coordinates

namespace WeightedVariation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {Y : Type} [TopologicalSpace Y] {m i : ℕ} {N : ProjectiveModel Y m}
    {w w' : ℤ} {V : WeightedVariation M w} {W : WeightedVariation M w'}
    {f : Fin i → Y → X}

theorem representation_ofFn (h : V.V.LocalHodgeRepresentation W.V) (hf : ∀ j, N.RegularInCharts M (f j)) :
    (sum (List.ofFn (fun j => pullback (hf j) V))).V.LocalHodgeRepresentation
      (sum (List.ofFn (fun j => pullback (hf j) W))).V := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  generalize List.finRange i = L
  induction L with
  | nil => exact representation_empty _ _
  | cons j L ih => exact representation_plus (h.pullback (hf j)) ih

private theorem empty_point_rank (x : X) : (empty M w).V.pointOrbitRank x = 0 := by
  apply Filtered.rank_eq_zero_of_le
  intro T _
  rw [Subsingleton.elim (α := Mat 0) T 0]
  exact Submodule.zero_mem _

theorem point_rank_ofFn (h : V.V.LocalHodgeRepresentation W.V)
    (he : ∀ x, V.V.pointOrbitRank x = W.V.pointOrbitRank x) (hf : ∀ j, N.RegularInCharts M (f j)) (y : Y) :
    (sum (List.ofFn (fun j => pullback (hf j) V))).V.pointOrbitRank y =
      (sum (List.ofFn (fun j => pullback (hf j) W))).V.pointOrbitRank y := by
  let S := fun L : List (Fin i) => sum (L.map (fun j => pullback (hf j) V))
  let T := fun L : List (Fin i) => sum (L.map (fun j => pullback (hf j) W))
  have hr (L : List (Fin i)) : (S L).V.LocalHodgeRepresentation (T L).V ∧
      (S L).V.pointOrbitRank y = (T L).V.pointOrbitRank y := by
    induction L with
    | nil => exact ⟨representation_empty _ _,(empty_point_rank y).trans (empty_point_rank y).symm⟩
    | cons j L ih =>
      have hh : (pullback (hf j) V).V.LocalHodgeRepresentation (pullback (hf j) W).V := h.pullback (hf j)
      exact ⟨representation_plus hh ih.1,point_rank_plus_of_representation hh ih.1 y (he (f j y)) ih.2⟩
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  exact (hr _).2

end WeightedVariation

namespace ModelObj

open WeightedVariation

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) {w w' : ℤ}
    (V : WeightedVariation B.M w) (W : WeightedVariation B.M w') (h : V.V.LocalHodgeRepresentation W.V)

include hB h

theorem arithmeticJointFinite_of_representation (hv : B.ArithmeticJointFinite V) : B.ArithmeticJointFinite W := by
  apply (B.arithmeticJointFinite_iff_ofFn W hB).mpr
  intro D i f hf
  exact (representation_ofFn h hf).finiteOptima D.smooth (D.finiteOptima_ofFn B V f hf hB hv)

theorem arithmeticJointFinite_iff_of_point_rank (he : ∀ x, V.V.pointOrbitRank x = W.V.pointOrbitRank x) :
    B.ArithmeticJointFinite V ↔ B.ArithmeticJointFinite W := by
  refine ⟨B.arithmeticJointFinite_of_representation hB V W h,fun hw => ?_⟩
  apply (B.arithmeticJointFinite_iff_ofFn V hB).mpr
  intro D i f hf
  let S := (sum (List.ofFn (fun j => pullback (hf j) V))).V
  let T := (sum (List.ofFn (fun j => pullback (hf j) W))).V
  have hd : S.data.e = T.data.e := by
    funext Z
    have hb : S.data.a Z = T.data.a Z + 0 :=
      Variation.orbit_shift_of_points (fun y => sub_eq_zero.mpr (point_rank_ofFn h he hf y)) Z
    exact congrArg (· - sdim Z) (hb.trans (add_zero _))
  change S.FiniteOptima
  unfold Variation.FiniteOptima
  rw [hd]
  exact D.finiteOptima_ofFn B W f hf hB hw

end ModelObj
end ZilberPink.Coordinates
