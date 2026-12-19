import ZilberPink.NodeHeckeInvariant
import ZilberPink.CMHeckeProduct

/-!
# The modular norm of the discriminant

The factor of automorphy cancels on each transformed sheet
after weighting by the denominator of the fractional linear
map. For the triangular representatives that weight is constant.
-/

namespace ZilberPink.Legendre.CM.Node

open Function Set Filter
open scoped Topology
noncomputable section

open UpperHalfPlane MatrixGroups

def slash (A : MatZ) (z : ℂ) := disc (frac A z) / (row A z 1 ^ 12 * disc z)

theorem slash_left (g : SL(2,ℤ)) {A : MatZ} (hA : 0 < A.det) {z : ℂ} (hz : 0 < z.im) :
    slash ((g : MatZ)*A) z = slash A z := by
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [slash,frac_mul _ hA hz,row_mul _ hA hz,disc_action g (frac_pos hA hz),mul_pow,mul_assoc]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (row_ne hg (frac_pos hA hz)))

theorem slash_right (A : MatZ) (g : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) :
    slash A (frac g z) = slash (A*(g : MatZ)) z := by
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [slash,slash,frac_mul _ hg hz,row_mul _ hg hz,disc_action g hz,mul_pow,mul_assoc]

def discProd (N : ℕ) (z : ℂ) := ∏ A : Rep N, disc (frac A.mat z)
def discNorm (N : ℕ) (z : ℂ) := discProd N z / disc z ^ Fintype.card (Rep N)

variable {N : ℕ} (hN : 0 < N)
include hN

theorem discProd_ne {z : ℂ} (hz : 0 < z.im) : discProd N z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun A _ => disc_ne (frac_pos (A.det_pos hN) hz)

theorem discNorm_ne {z : ℂ} (hz : 0 < z.im) : discNorm N z ≠ 0 :=
  div_ne_zero (discProd_ne hN hz) (pow_ne_zero _ (disc_ne hz))

theorem discNorm_eq {z : ℂ} (hz : 0 < z.im) :
    discNorm N z = (∏ A : Rep N, (A.mat 1 1 : ℂ) ^ 12) * ∏ A : Rep N, slash A.mat z := by
  have hc : (∏ _ : Rep N, disc z) = disc z ^ Fintype.card (Rep N) := by simp
  rw [discNorm,discProd,← hc,← Finset.prod_div_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun A _ => ?_
  have he : row A.mat z 1 = (A.mat 1 1 : ℂ) := by simp [row,A.low]
  have hn := row_ne (A.det_pos hN) hz
  rw [slash,← he]
  field_simp

theorem modular_discNorm : Modular (discNorm N) := by
  apply modular_of_action
  · intro z hz
    refine (Finset.analyticAt_fun_prod _ fun (A : Rep N) _ => ?_).div
      ((lift_analytic CuspForm.discriminant hz).pow _) (pow_ne_zero _ (disc_ne hz))
    exact (lift_analytic CuspForm.discriminant (frac_pos (A.det_pos hN) hz)).comp (analytic_frac (A.det_pos hN) hz)
  intro g z hz
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [discNorm_eq hN (frac_pos hg hz),discNorm_eq hN hz]
  apply congrArg
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  rw [← Equiv.prod_comp e (fun A => slash A.mat z)]
  refine Finset.prod_congr rfl fun A _ => ?_
  obtain ⟨a,ha⟩ := he A
  rw [slash_right _ g hz,ha,slash_left _ ((e A).det_pos hN) hz]

theorem modular_discNorm_inv : Modular (fun z => (discNorm N z)⁻¹) where
  analytic z hz := ((modular_discNorm hN).analytic z hz).inv (discNorm_ne hN hz)
  inv z hz := congrArg Inv.inv ((modular_discNorm hN).inv z hz)
  shift z hz := congrArg Inv.inv ((modular_discNorm hN).shift z hz)

end
end ZilberPink.Legendre.CM.Node
