import Mathlib.RingTheory.MvPolynomial.Basic
import ZilberPink.QTAffineField

/-!
# A lower bound from a box of exponents

Only power growth is needed in the argument with jets.
An exponent box is enough and avoids an exact Hilbert
function calculation.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

theorem box_le_finrank_totalDegree (h d : ℕ) :
    d^h ≤ finrank ℂ (restrictTotalDegree (Fin h) ℂ (h*d)) := by
  let s : Set (Fin h →₀ ℕ) := {a | a.sum (fun _ x => x) ≤ h*d}
  let f := fun v : Fin h → Fin d => Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  have hb (v) : f v ∈ s := by
    change (f v).sum (fun _ x => x) ≤ h*d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum fun i _ => (v i).isLt.le).trans_eq (by simp)
  let g := fun v => (⟨f v,hb v⟩ : s)
  have hi : Function.Injective g := by
    intro a b he
    have eq := Finsupp.equivFunOnFinite.symm.injective (congrArg Subtype.val he)
    exact funext fun i => Fin.ext (congrFun eq i)
  let B : Basis s ℂ (restrictTotalDegree (Fin h) ℂ (h*d)) := basisRestrictSupport ℂ s
  simpa using (B.linearIndependent.comp g hi).fintype_card_le_finrank

end
end ZilberPink.Coordinates.Jets
