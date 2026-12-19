import ZilberPink.TSSlots
import ZilberPink.EALow
import ZilberPink.WeightTwoLine

/-!
# Adjoining the Tate line to a simultaneous list

The orbit dimension is unchanged by a slot of a single
Hodge type. In particular one can include the line of
type (1,1) and use it and its dual in tensor expressions.
-/

namespace ZilberPink.Coordinates.PureSlot

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- The integral line of type (1,1), i.e. the inverse Tate twist. -/
noncomputable def tate : PureSlot M := ⟨1, WeightTwoLine.variation M⟩

variable {M} [IrreducibleSpace X] (L : List (PureSlot M)) (S : PureSlot M)

theorem adjoin_of_single_type {p : ℤ} (h : ∀ i, S.V.label i = p) (Z : Subvariety X) :
    a (S :: L) Z = a L Z := by
  have hi := S.V.domain_le_lowerEntries Z
  simp only [lowerEntries, h, lt_self_iff_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero] at hi
  have hl := S.End.V.directSum_domain_le (endSum L).V (S.End.weight.trans (endSum L).weight.symm) Z
  change (endSum (S :: L)).V.data.a Z ≤ S.V.endomorphisms.data.a Z + (endSum L).V.data.a Z at hl
  rw [S.V.endomorphisms_orbit, ← a_eq_endSum, ← a_eq_endSum] at hl
  exact le_antisymm (by omega) (le_cons L S Z)

theorem adjoin_tate (Z : Subvariety X) : a (tate M :: L) Z = a L Z :=
  adjoin_of_single_type L (tate M) (p := 1) (fun _ => rfl) Z

theorem endSum_tate_defect : (endSum (tate M :: L)).V.data.e = (endSum L).V.data.e := by
  funext Z
  change (endSum (tate M :: L)).V.data.a Z - sdim Z = (endSum L).V.data.a Z - sdim Z
  rw [← a_eq_endSum, ← a_eq_endSum, adjoin_tate]

variable {L S}

/-- Tensor subquotients can use both signs of Tate twist.
The ambient optimality test does not need the extra slot. -/
theorem TensorSubquotient.optima_subset_of_tate (h : TensorSubquotient (tate M :: L) S)
    (hs : M.Smooth) (A : Set (Subvariety X)) : optima S.V.data.e A ⊆ optima (endSum L).V.data.e A := by
  rw [← endSum_tate_defect L]
  exact h.represents.optima_subset hs A

theorem TensorSubquotient.finiteOptima_of_tate (h : TensorSubquotient (tate M :: L) S)
    (hs : M.Smooth) (hf : (endSum L).V.FiniteOptima) : S.V.FiniteOptima :=
  fun A hA => (hf A hA).subset (h.optima_subset_of_tate hs (inside A))

end ZilberPink.Coordinates.PureSlot
