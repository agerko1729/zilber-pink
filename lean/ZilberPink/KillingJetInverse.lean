import ZilberPink.KillingJetMatrix
import ZilberPink.GaugeLineConjugate

/-! The inverse Killing form supplies a canonical auxiliary tensor. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates Matrix
open scoped Matrix
noncomputable section

variable {r : ℕ} {x y : ℂ} {A B : Data r}

namespace LineJet

theorem killing_inverse {M : Mat r} (hd : M.det ≠ 0)
    (h : BracketMap M (bracket A x) (bracket B y)) :
    M * ((killing A x)⁻¹ * Mᵀ) = (killing B y)⁻¹ := by
  have ht : IsUnit Mᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [det_transpose])
  rw [← killing_isometry hd h,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [mul_assoc,Mᵀ.nonsing_inv_mul ht,mul_one,
    M.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hd)]

theorem killing_acted (σ : ArithmeticAut) (A : Data r) (hx : IsAlgebraic ℚ x) :
    killing (act A σ) x = (killing A x).map σ := by
  ext i j
  simp only [killing_apply,Matrix.map_apply,Matrix.trace,diag_apply,Matrix.mul_apply,map_sum,map_mul]
  unfold act conjugate
  rw [ArithmeticAut.fix σ.symm hx]
  rfl

end LineJet

open AffineLine LineJet
variable {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {b : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.killing_det_ne (h : Presents D b U) (hx : x ∉ P) : (killing U x).det ≠ 0 := by
  obtain ⟨_,_,C,_,hb⟩ := h
  let w := AffineLine.of x hx
  let M := C.C w x
  have hd : M.det ≠ 0 := C.det w
  have ht : Mᵀ * killing U x * M = (D.E.killing ℂ).toMatrix' := by
    apply trace_isometry (J := D.E.adjointMap ℂ) (K := adjoint U x) hd
    intro u v
    rw [adjoint_apply,D.E.adjoint_mulVec]
    exact (C.bracket_frame (D.E.br ℂ) w u v).symm.trans (hb w _ _)
  have hn := D.nondegenerate_killing ℂ
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix'_iff,Matrix.nondegenerate_iff_det_ne_zero,← ht,det_mul,det_mul] at hn
  exact fun hk => hn (by rw [hk,mul_zero,zero_mul])

end
end ZilberPink.Fuchsian.FilteredLine
