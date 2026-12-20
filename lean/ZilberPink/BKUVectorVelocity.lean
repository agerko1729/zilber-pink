import ZilberPink.BKUVectorPolynomial
import ZilberPink.DyadicIndexStable

/-!
# First-order divisibility for a dyadic polynomial congruence

Connectedness is unnecessary. The congruence kernel is a
stable lattice, so a fixed multiple of each Lie derivative
preserves it.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open ShortRows Coordinates
noncomputable section
local notation "R" => ℤ_[2]

variable {r d L : ℕ}

def rowRate (X : Matrix (Fin r) (Fin r) ℤ) (v : ZVec (Poly.width r d)) : ℤ :=
  dotProduct (Poly.initial r d) ((Poly.velocity d ℤ X).mulVec v)

theorem dvd_rowRate {G : Set (Mat r)} (hG : RationalGroup G)
    (X : Matrix (Fin r) (Fin r) ℤ) (hx : X.map (Int.castRingHom ℂ) ∈ lieSpace hG)
    (v : ZVec (Poly.width r d))
    (h : ∀ T ∈ Set.range (PadicLie.representation (PadicLie.group hG 2)),
      (2:R)^L ∣ MvPolynomial.eval₂ (Int.castRingHom R) (coordinates T) (Poly.decode ℤ r d v).val) :
    2^L ∣ Action.derivativeScale (Poly.width r d) * (rowRate X v).natAbs := by
  let τ := PadicLie.representation (PadicLie.group hG 2)
  let A := coefficientAction τ d
  have hv : column v ∈ A.bandKernel L := by
    apply A.mem_bandKernel.mpr
    intro g
    rw [digit_eq_zero,← (presentation τ d).rows,row_eq,project_eval]
    exact h _ (Set.mem_range_self g)
  have he := PadicLie.velocity_on_stable hG (A.stable_bandKernel L) hx _ hv
  have hh := A.mem_bandKernel.mp he 1
  rw [digit_eq_zero,A.row_one,map_smul,smul_eq_mul] at hh
  have hm : ((Poly.velocity d ℤ X).map (Int.castRingHom R)).mulVec (column v) =
      column ((Poly.velocity d ℤ X).mulVec v) :=
    funext fun i => ((Int.castRingHom R).map_mulVec _ v i).symm
  rw [hm] at hh
  change (2:R)^L ∣ (Action.derivativeScale (Poly.width r d):R) *
    test (Poly.initial r d) (column ((Poly.velocity d ℤ X).mulVec v)) at hh
  rw [test_column,← Int.cast_natCast,← Int.cast_mul] at hh
  have hi := (PadicInt.pow_p_dvd_int_iff _ _).mp hh
  simpa [rowRate,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hi

private theorem mulVec_height {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ) (v : ZVec q) :
    height (A.mulVec v) ≤ size (fun j i => A i j) * height v := by
  change ∑ i, (dotProduct (A i) v).natAbs ≤ (∑ j, ∑ i, (A i j).natAbs) * height v
  rw [Finset.sum_comm,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => dot_le _ _

theorem rowRate_bound (X : Matrix (Fin r) (Fin r) ℤ) {H : ℕ} (hx : ∀ i j, (X i j).natAbs ≤ H)
    (v : ZVec (Poly.width r d)) :
    (rowRate X v).natAbs ≤ (height (Poly.initial r d)*Poly.velocityBound r d)*H*height v := by
  apply (dot_le _ _).trans
  rw [mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_assoc]
  exact (mulVec_height _ _).trans (Nat.mul_le_mul_right _ (Poly.velocity_size d X hx))

end
end ZilberPink.DyadicOrbit.MatrixRows
