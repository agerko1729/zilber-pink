import ZilberPink.SchneiderSignal

/-!
# The elliptic signal is evaluation of a nonzero polynomial
-/

namespace ZilberPink.Schneider

open Legendre.AtInfinity Legendre.CuspBalance Polynomial Filter
open scoped Topology
noncomputable section

open RatioLog

variable {L : ℕ} (c : Grid L → ℤ)

def gridPoly : Bivar := ∑ i : Grid L, monomial i.1.val (monomial i.2.val (c i:ℂ))

theorem grid_coeff (p q : ℕ) :
    ((gridPoly c).coeff p).coeff q = ∑ i : Grid L, if i.1.val = p ∧ i.2.val = q then (c i:ℂ) else 0 := by
  rw [gridPoly,finsetSum_coeff,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1.val = p <;> simp [coeff_monomial,h]

theorem grid_nonzero (hc : c ≠ 0) : gridPoly c ≠ 0 := by
  intro h
  apply hc
  funext i
  have he := grid_coeff c i.1.val i.2.val
  rw [h,coeff_zero,coeff_zero,Finset.sum_eq_single i] at he
  · simpa using he.symm
  · intro j _ hn
    exact if_neg (fun hh => hn (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2)))
  simp

theorem grid_degree : (gridPoly c).natDegree ≤ L ∧ innerDegree (gridPoly c) ≤ L := by
  have hh (p q : ℕ) (h : L < p ∨ L < q) : ((gridPoly c).coeff p).coeff q = 0 := by
    rw [grid_coeff]
    exact Finset.sum_eq_zero fun i _ => if_neg (by have := i.1.isLt; have := i.2.isLt; omega)
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun p hp => ?_,Finset.sup_le fun p _ =>
    natDegree_le_iff_coeff_eq_zero.mpr fun q hq => hh p q (.inr hq)⟩
  exact Polynomial.ext fun q => (hh p q (.inl hp)).trans (coeff_zero _).symm

theorem signal_grid (D : Curve) (u β : ℂ) :
    D.signal u c β = fun z => value (gridPoly c) (D.line u 1 z) (D.line u β z) := by
  funext z
  rw [Curve.signal,gridPoly,value,eval₂_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_monomial]
  change _ = (monomial i.2.val (c i:ℂ)).eval (D.line u β z) * _
  rw [eval_monomial]
  ring

end
end ZilberPink.Schneider
