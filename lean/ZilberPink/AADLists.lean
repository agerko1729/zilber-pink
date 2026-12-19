import ZilberPink.AADTrace
import ZilberPink.MXSlots
import ZilberPink.MTListPullback

/-!
# Loop traces of lists and their simultaneous pullbacks

The two lists can have different weights. For lists
with several weights take endomorphisms slot by slot.
-/

namespace ZilberPink.Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {k l : ℤ}

namespace WeightedVariation

theorem trace_plus (V W : WeightedVariation M k) {x : X} (γ : Path (M.point x) (M.point x)) :
    ((V.plus W).V.transportChange γ).l.trace = (V.V.transportChange γ).l.trace + (W.V.transportChange γ).l.trace :=
  (congrArg Matrix.trace (V.V.directSum_transport W.V (V.weight.trans W.weight.symm) γ)).trans
    (HodgeSum.trace_block _ _)

theorem equalLoopTraces_empty : (empty M k).V.EqualLoopTraces (empty M l).V := by
  intro x γ
  change Matrix.trace (show Mat 0 from _) = Matrix.trace (show Mat 0 from _)
  simp [Matrix.trace]

theorem equalLoopTraces_plus {V W : WeightedVariation M k} {A B : WeightedVariation M l}
    (h : V.V.EqualLoopTraces A.V) (g : W.V.EqualLoopTraces B.V) :
    (V.plus W).V.EqualLoopTraces (A.plus B).V := by
  intro x γ
  rw [trace_plus,trace_plus,h x γ,g x γ]

theorem equalLoopTraces_sum {L : List (WeightedVariation M k)} {K : List (WeightedVariation M l)}
    (h : List.Forall₂ (fun A B => A.V.EqualLoopTraces B.V) L K) : (sum L).V.EqualLoopTraces (sum K).V := by
  induction h with
  | nil => exact equalLoopTraces_empty
  | cons h _ ih => exact equalLoopTraces_plus h ih

theorem equalLoopTraces_ofFn {Y : Type} [TopologicalSpace Y] {m i : ℕ} {N : ProjectiveModel Y m}
    {V : WeightedVariation M k} {W : WeightedVariation M l} (h : V.V.EqualLoopTraces W.V)
    {f : Fin i → Y → X} (hf : ∀ j, N.RegularInCharts M (f j)) :
    (sum (List.ofFn (fun j => pullback (hf j) V))).V.EqualLoopTraces
      (sum (List.ofFn (fun j => pullback (hf j) W))).V := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  generalize List.finRange i = L
  induction L with
  | nil => exact equalLoopTraces_empty
  | cons j L ih => exact equalLoopTraces_plus (h.pullback (hf j)) ih

end WeightedVariation

namespace PureSlot

theorem equalLoopTraces_endSum {L K : List (PureSlot M)} (h : List.Forall₂ (fun A B => A.V.EqualLoopTraces B.V) L K) :
    (endSum L).V.EqualLoopTraces (endSum K).V := by
  induction h with
  | nil => exact WeightedVariation.equalLoopTraces_empty
  | cons h _ ih => exact WeightedVariation.equalLoopTraces_plus h.endomorphisms ih

end PureSlot
end ZilberPink.Coordinates
