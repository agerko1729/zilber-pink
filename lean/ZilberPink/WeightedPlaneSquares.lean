import ZilberPink.WeightedPlaneNorm

/-!
# The square identity for successive weights

The integrand for the next weight is the sum of two
integrands for the current weight, tested on f and z f.
-/

namespace ZilberPink.RiemannCover.WeightedPlane

open Function Set Filter MeasureTheory Energy
noncomputable section

theorem balance (z b c : ℂ) :
    h z * ‖b + star z * c / h z‖^2 + ‖c‖^2 / h z = ‖b‖^2 + ‖z*b+c‖^2 := by
  have hh : (h z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h_ne z)
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul',Complex.star_def,map_add,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  field_simp
  rw [h_complex,Complex.star_def]
  ring

def gap (N : ℕ) (z a b c : ℂ) : ℝ :=
  h z ^ N * ‖a‖^2 - h z ^ N * ‖b + N * star z * c / h z‖^2 -
    N * (h z ^ N / h z ^ 2 * ‖c‖^2)

theorem gap_succ (N : ℕ) (z a b c : ℂ) :
    gap (N+1) z a b c = gap N z a b c + gap N z (z*a) (c+z*b) (z*c) := by
  let d := b + (N : ℂ) * star z * c / h z
  have hd : c + z*b + (N : ℂ) * star z * (z*c) / h z = z*d + c := by unfold d; ring
  have he : b + (↑(N+1) : ℂ) * star z * c / h z = d + star z * c / h z := by
    unfold d
    push_cast
    ring
  have hz : ‖z‖^2 = h z - 1 := by unfold h; ring
  unfold gap
  rw [hd,he,show b + (N : ℂ) * star z * c / h z = d from rfl,
    pow_succ (h z) N,norm_mul z a,norm_mul z c,mul_pow,mul_pow,hz,Nat.cast_add,Nat.cast_one]
  have hx := balance z d c
  have hh := h_ne z
  generalize ‖d + star z * c / h z‖^2 = A at hx ⊢
  field_simp at hx ⊢
  linear_combination - h z * hx

end
end ZilberPink.RiemannCover.WeightedPlane
