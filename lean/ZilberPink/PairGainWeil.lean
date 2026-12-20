import ZilberPink.PairGainIdeals
import ZilberPink.TransportAdjointSkew
import ZilberPink.RepresentativeObstruction

/-!
# The Weil adjoint preserves the point Lie algebra
-/

namespace ZilberPink.Coordinates.PairGain

open Set Matrix
open scoped ComplexOrder
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} (hB : Polarized w a Q B)

include hB

theorem point_adjoint {A : Mat r} (hA : A ∈ lie (pointGroup w a B)) :
    ∃ T ∈ lie (pointGroup w a B), A.conjTranspose * weilForm w a Q B = weilForm w a Q B * T := by
  let N := Q.map (algebraMap ℚ ℂ)
  let P := N.transpose
  let C := torusOperator w a B Complex.I
  let G := pointGroup w a B
  let hG := rational_pointGroup w a B hB.basis
  let L := lieSpace hG
  let Z := A.map (starRingEnd ℂ)
  have hz : Z ∈ L := hG.conj_mem_lie hA
  obtain ⟨c,hc,he⟩ : ∃ c : ℂ, c • (1 : Mat r) ∈ L ∧ Z.transpose * N + N * Z = c • N := by
    by_cases hw : w = 0
    · refine ⟨0,by simp,?_⟩
      have h := lie_formIsometries (lieSpace_mono hG (rational_formIsometries Q) (hB.pointGroup_le_isometries hw) hz)
      change Z.transpose * N = -(N * Z) at h
      rw [h,neg_add_cancel,zero_smul]
    obtain ⟨c,hh⟩ := lie_pointGroup_similitude hB hz
    exact ⟨c,L.smul_mem _ (one_mem_lie_of_weight_ne_zero hw a B hB.basis),hh⟩
  let U := c • (1 : Mat r) - Z
  have hu : U ∈ L := L.sub_mem hc hz
  have hm : A.conjTranspose * P = P * U := by
    have hh := congrArg transpose he
    simp only [transpose_add,transpose_mul,transpose_transpose,transpose_smul] at hh
    change P * Z + A.conjTranspose * P = c • P at hh
    rw [show P * U = c • P - P * Z by rw [show U = _ - Z from rfl,mul_sub,mul_smul_comm,mul_one]]
    exact eq_sub_iff_add_eq'.mpr hh
  have hC : C ∈ G := torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hB.basis Complex.I_ne_zero)
  have hunit := isUnit_iff_ne_zero.mpr (hG.det_ne hC)
  have hi : sandwich C⁻¹ C 1 = 1 := by
    change C⁻¹ * 1 * C = 1
    rw [mul_one,C.nonsing_inv_mul hunit]
  refine ⟨C⁻¹ * U * C,hG.sandwich_lie (hG.inv_mem hC) hC hi hu,?_⟩
  change A.conjTranspose * (P * C) = (P * C) * (C⁻¹ * U * C)
  rw [← mul_assoc,hm]
  simp only [mul_assoc,C.mul_nonsing_inv_cancel_left _ hunit]

theorem semisimple_point_derived : LieAlgebra.IsSemisimple ℂ (derived (rational_pointGroup w a B hB.basis)) :=
  semisimple_derived _ (weil_posDef hB) (fun _ h => point_adjoint hB h)

theorem finite_point_ideals :
    {K | ∃ J : Submodule ℂ (Mat r), Ideal (pointGroup w a B) J ∧ K = derivedSpan (pointGroup w a B) ⊓ J}.Finite :=
  finite_restrictions (rational_pointGroup w a B hB.basis) (weil_posDef hB) (fun _ h => point_adjoint hB h)

end
end ZilberPink.Coordinates.PairGain
