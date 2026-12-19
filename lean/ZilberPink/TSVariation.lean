import ZilberPink.TSSubquotient
import ZilberPink.TRProjection

/-!
# Local Hodge subquotients of tensor expressions

In two flat markings, one tensor expression and two rational
maps work on a whole neighborhood. The intermediate space
needs no independently supplied variation or polarization.
The source and target variations may have different weights.
-/

namespace ZilberPink.Coordinates.Variation

variable {X : Type} [TopologicalSpace X] {n r s t : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

def ChartTensorSubquotient (i j : X) (T : TensorExpr r t) (P : RationalSubquotient t s) (x : X) : Prop :=
  x ∈ V.patch i ∧ x ∈ W.patch j ∧ ∀ z ≠ 0,
    P.Intertwines (T.action (torusOperator V.weight V.label (V.H i x) z))
      (torusOperator W.weight W.label (W.H j x) z)

def LocalTensorSubquotient : Prop :=
  ∀ x, ∃ (i j : X) (t : ℕ) (T : TensorExpr r t) (P : RationalSubquotient t s),
    M.Near x (V.ChartTensorSubquotient W i j T P)

variable {V W} {i j x : X} {T : TensorExpr r t} {P : RationalSubquotient t s}

theorem ChartTensorSubquotient.representation (h : V.ChartTensorSubquotient W i j T P x) :
    V.ChartRepresentation W i j (P.induced ∘ T.action) x := by
  obtain ⟨hi, hj, he⟩ := h
  have hB := (V.polarized i x hi).basis
  have hd : ∀ z ≠ 0, (torusOperator V.weight V.label (V.H i x) z).det ≠ 0 :=
    fun _ hz => torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB hz)
  have hr := (P.regularHom hd (T.regularHom (rational_torusHull hd)) he).1
  rw [torusHull_torusOperator _ _ hB] at hr
  exact ⟨hi, hj, hr, fun z hz => P.induced_eq (he z hz)⟩

theorem LocalTensorSubquotient.representation (h : V.LocalTensorSubquotient W) :
    V.LocalHodgeRepresentation W := by
  intro x
  obtain ⟨i, j, _, T, P, hh⟩ := h x
  exact ⟨i, j, P.induced ∘ T.action, hh.mono fun _ h' => h'.representation⟩

variable [IrreducibleSpace X]

theorem LocalTensorSubquotient.optima_subset (h : V.LocalTensorSubquotient W)
    (hs : M.Smooth) (A : Set (Subvariety X)) : optima W.data.e A ⊆ optima V.data.e A :=
  h.representation.optima_subset hs A

theorem LocalTensorSubquotient.finiteOptima (h : V.LocalTensorSubquotient W)
    (hs : M.Smooth) (hV : V.FiniteOptima) : W.FiniteOptima :=
  h.representation.finiteOptima hs hV

end ZilberPink.Coordinates.Variation
