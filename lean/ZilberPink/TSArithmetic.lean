import ZilberPink.BFTransfer
import ZilberPink.MXProjection
import ZilberPink.TSGenerated

/-!
# Arithmetic powers, complex pullbacks and Hodge subquotients

The arithmetic premise can be stated with the original
pure slots, their joint group and the Tate line. It implies
finiteness for tensor subquotients after simultaneous
complex pullbacks, on every closed input on the source.
-/

namespace ZilberPink.Coordinates

namespace PureSlot

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m i : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m}

theorem endSum_pullback (L : List (PureSlot N)) {f : X → Y} (hf : M.RegularInCharts N f) :
    endSum (L.map (pullback hf)) = WeightedVariation.pullback hf (endSum L) := by
  rw [endSum, endSum, WeightedVariation.pullback_sum, List.map_map, List.map_map]
  rfl

theorem endSum_flatten (K : List (List (PureSlot M))) :
    endSum K.flatten = WeightedVariation.sum (K.map endSum) := by
  induction K with
  | nil => rfl
  | cons L K ih =>
    rw [List.flatten_cons, endSum, List.map_append, WeightedVariation.sum_append, List.map_cons,
      WeightedVariation.sum, ← ih]
    rfl

/-- One entire copy of the target list per map. -/
noncomputable def copies (L : List (PureSlot N)) {f : Fin i → X → Y} (hf : ∀ j, M.RegularInCharts N (f j)) :
    List (PureSlot M) :=
  ((List.finRange i).map fun j => L.map (pullback (hf j))).flatten

theorem endSum_copies (L : List (PureSlot N)) {f : Fin i → X → Y} (hf : ∀ j, M.RegularInCharts N (f j)) :
    endSum (copies L hf) = WeightedVariation.sum
      ((List.finRange i).map fun j => WeightedVariation.pullback (hf j) (endSum L)) := by
  rw [copies, endSum_flatten, List.map_map]
  simp only [Function.comp_def, endSum_pullback]

end PureSlot

namespace ModelObj

open PureSlot

variable (B : ModelObj) (L : List (PureSlot B.M))

/-- Finiteness on arithmetic inputs of products with an
auxiliary parameter. Orbit dimensions use the full joint
torus at the original weights, with the Tate line. -/
def ArithmeticListFinite : Prop :=
  ∀ (D : ModelObj), D.M.StableOverAlgebraics → ∀ (i : ℕ) (A : Set (D.power B i).X),
    Chow.DefinedOverAlgebraics (D.power B i).M.chow A →
      (optima (fun Z => a (tate _ :: copies L (D.slot_regular B i)) Z - sdim Z) (inside A)).Finite

theorem arithmeticListFinite_iff : B.ArithmeticListFinite L ↔ B.ArithmeticJointFinite (endSum L) := by
  have he (D : ModelObj) (i : ℕ) :
      (fun Z => a (tate _ :: copies L (D.slot_regular B i)) Z - sdim Z) =
        (D.joint B (endSum L) i).V.data.e := by
    funext Z
    rw [adjoin_tate, a_eq_endSum, endSum_copies]
    rfl
  simp only [ArithmeticListFinite, ArithmeticJointFinite, he]

variable {B L} (h : B.ArithmeticListFinite L) (hb : B.M.StableOverAlgebraics) (C : ModelObj)
include h hb

theorem ArithmeticListFinite.copies {i : ℕ} {f : Fin i → C.X → B.X}
    (hf : ∀ j, C.M.RegularInCharts B.M (f j)) :
    (endSum (PureSlot.copies L hf)).V.FiniteOptima := by
  rw [endSum_copies, ← List.ofFn_eq_map]
  exact C.finiteOptima_ofFn B (endSum L) f hf hb ((B.arithmeticListFinite_iff L).mp h)

theorem ArithmeticListFinite.tensor {i : ℕ} {f : Fin i → C.X → B.X}
    (hf : ∀ j, C.M.RegularInCharts B.M (f j)) {S : PureSlot C.M}
    (hq : TensorGenerated (PureSlot.copies L hf) S) : S.V.FiniteOptima :=
  hq.finiteOptima C.smooth (h.copies hb C hf)

theorem ArithmeticListFinite.tensor_pullback {f : C.X → B.X} (hf : C.M.RegularInCharts B.M f)
    {S : PureSlot C.M} (hq : TensorGenerated (L.map (pullback hf)) S) : S.V.FiniteOptima := by
  apply hq.finiteOptima C.smooth
  rw [endSum_pullback]
  let W := endSum L
  have hk : ∀ U ∈ [WeightedVariation.pullback hf W],
      ∃ (g : C.X → B.X) (hg : C.M.RegularInCharts B.M g), WeightedVariation.pullback hg W = U :=
    fun _ hu => ⟨f, hf, (List.mem_singleton.mp hu).symm⟩
  have hh := C.finiteOptima_of_pullbacks B W _ hk hb ((B.arithmeticListFinite_iff L).mp h)
  rwa [WeightedVariation.sum_singleton] at hh

end ModelObj
end ZilberPink.Coordinates
