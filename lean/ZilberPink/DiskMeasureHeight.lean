import ZilberPink.DiskMeasureFormula

/-!
# The joint affine height budget in the product formula
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FunctionField

variable {n : ℕ}

open MeasureTheory MeasureConstruction Filter

variable (P : Distribution n)

theorem polynomial_finite {p : ZPoly n} (hp : p ≠ 0) (v : ZPoly n) :
    Real.log (atPlace (some v) (incl n p)) ≤ 0 := by
  rw [log_atPlace _ (map_ne hp),orders_incl hp,neg_nonpos]
  change 0 ≤ ((divisor p).2 v:ℝ)
  unfold divisor
  simp

theorem polynomial_infinity {p : ZPoly n} (hp : p ≠ 0) :
    Real.log (atPlace none (incl n p)) = p.totalDegree := by
  rw [log_atPlace _ (map_ne hp),orders_incl hp]
  simp [place,divisor]

def coordinate (i : Fin n) : K n := incl n (MvPolynomial.X i)

theorem coordinate_nonzero (i : Fin n) : coordinate i ≠ 0 := map_ne (MvPolynomial.X_ne_zero i)

theorem coordinate_eq : ∀ᵐ z ∂P.μ, ∀ i, arch (coordinate i) z = z i := by
  filter_upwards [arch_ae P] with z hz i
  obtain ⟨φ,hφ,h⟩ := hz
  rw [← hφ,coordinate,h,DiskObstruction.cast,MvPolynomial.map_X,MvPolynomial.eval_X]

theorem coordinate_finite (i : Fin n) (p : ZPoly n) : Real.log (atPlace (some p) (coordinate i)) ≤ 0 :=
  polynomial_finite (MvPolynomial.X_ne_zero i) p

theorem coordinate_infinity (i : Fin n) : Real.log (atPlace none (coordinate i)) = 1 := by
  rw [coordinate,polynomial_infinity (MvPolynomial.X_ne_zero i),MvPolynomial.totalDegree_X,Nat.cast_one]

def archHeight (z : Vec n) := Real.log (max 1 ‖z‖)

theorem archHeight_bounds (z : Vec n) : 0 ≤ archHeight z ∧ archHeight z ≤ fs z/2 := by
  refine ⟨Real.log_nonneg (le_max_left _ _),(Real.log_le_iff_le_exp (by positivity)).mpr ?_⟩
  exact max_le (Real.one_le_exp_iff.mpr (by linarith [fs_nonneg z]))
    ((pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr (fs_bound z))

theorem coordinate_height :
    Integrable archHeight P.μ ∧ P.infinity + (∫ z, archHeight z ∂P.μ) ≤ P.cost := by
  have hm : Measurable (archHeight : Vec n → ℝ) := (measurable_const.max measurable_norm).log
  have hi : Integrable archHeight P.μ := P.integrable.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (archHeight_bounds z).1]
    exact (archHeight_bounds z).2)
  exact ⟨hi,add_le_add_right (integral_mono hi P.integrable (fun z => (archHeight_bounds z).2)) _⟩

end FunctionField
end
end ZilberPink.Precision.DiskMoments
