import ZilberPink.CMQuadratic
import ZilberPink.CMMatrices

/-!
# A positive nonsquare determinant fixing a quadratic argument
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

open Coordinates.UpperCharts

private theorem nonsquare (m : ℕ) (h : 0 < m) (i : ℕ) : i*i ≠ m*m+m := by
  intro he
  rcases le_or_gt i m with hi | hi
  · have hh := Nat.mul_le_mul hi hi
    omega
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hi)
  simp only [Nat.succ_eq_add_one,add_mul,mul_add,mul_one,one_mul] at hh
  omega

/-- If the negative of the discriminant is $m>0$, adding $m$
to the diagonal of a traceless matrix gives determinant $m^2+m$. -/
theorem exists_fix {z : ℂ} (hz : 0 < z.im) (hq : QuadraticSlope z) :
    ∃ N : ℕ, 0 < N ∧ (∀ i : ℕ, i*i ≠ N) ∧ ∃ A : MatZ, A.det = N ∧ frac A z = z := by
  obtain ⟨d,a,b,_,he,hD⟩ := integral_quadratic hz hq
  let m := (-(a^2+4*d*b)).toNat
  have hm : (m : ℤ) = -(a^2+4*d*b) := Int.toNat_of_nonneg (neg_nonneg.mpr hD.le)
  have hp : 0 < m := Nat.cast_pos.mp (hm.symm ▸ neg_pos.mpr hD)
  let A : MatZ := !![(m : ℤ)+a, 2*b; 2*d, (m : ℤ)-a]
  have ha : A.det = ↑(m*m+m : ℕ) := by
    simp [A,Matrix.det_fin_two]
    linear_combination -hm
  have hN : 0 < m*m+m := by omega
  refine ⟨m*m+m,hN,nonsquare m hp,A,ha,?_⟩
  unfold frac
  have hn : 0 < A.det := ha.symm ▸ Nat.cast_pos.mpr hN
  apply (div_eq_iff (row_ne hn hz)).mpr
  simp [row,A]
  linear_combination -2 * he

end CM
end
end ZilberPink.Legendre
