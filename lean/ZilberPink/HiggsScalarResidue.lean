import ZilberPink.HiggsScalarMatrix
import ZilberPink.PlaneComparisonSpectrum
import ZilberPink.DiskGaugePair

/-!
# Removing the cyclic part of the ramified logarithmic residue
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates HodgeMinors Residue Matrix Filter Fuchsian DiskFlow LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {T : Mat r} (D : Residue.Data T) (c : ℂ) {t : ℂ}

theorem nil_unit {N : Mat r} (h : IsNilpotent N) : UnitSpectrum N := by
  intro v x hv he
  refine ⟨0,le_rfl,zero_lt_one,?_⟩
  rw [Rat.cast_zero]
  have hp (n : ℕ) : (N^n).mulVec v = x^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,he,smul_smul,pow_succ]
  obtain ⟨n,hn⟩ := h
  by_contra hx
  exact smul_ne_zero (pow_ne_zero _ hx) hv ((hp n).symm.trans (by rw [hn,zero_mulVec]))

def scaledResidue (D : Residue.Data T) (t : ℂ) := (t⁻¹ * D.m * turn⁻¹) • D.L
def nilResidue (D : Residue.Data T) (t : ℂ) := (t⁻¹ * turn⁻¹) • D.N

private theorem scaled_projection (i : Fin D.m) (t : ℂ) :
    scaledResidue D t * projection D.S i - projection D.S i * nilResidue D t =
      (t⁻¹ * (i.val:ℂ)) • projection D.S i := by
  have he : t⁻¹*(D.m:ℂ)*turn⁻¹ * D.eigen i = t⁻¹*i.val := by unfold Residue.Data.eigen; field_simp [D.m_ne,turn_ne]
  have hn : t⁻¹*(D.m:ℂ)*turn⁻¹ * (D.m:ℂ)⁻¹ = t⁻¹*turn⁻¹ := by field_simp [D.m_ne]
  simp only [scaledResidue,nilResidue,Residue.Data.L,smul_mul_assoc,add_mul,D.part_mul,mul_smul_comm,
    (commute_projection D.commute_S i).eq,smul_add,smul_smul,he,hn,add_sub_cancel_right]

private theorem derivative_one (ht : t ≠ 0) (i : Fin D.m) :
    Between (nilResidue D) (scaledResidue D) (fun z => (c*z)^i.val • projection D.S i) t := by
  have hx : (i.val:ℂ) * (c*t)^(i.val-1) * (c*1) = (c*t)^i.val * (t⁻¹ * i.val) := by
    cases i.val with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,pow_succ]; field_simp
  apply (((hasDerivAt_id t).const_mul c).fun_pow i.val |>.smul_const (projection D.S i)).congr_deriv
  change ((i.val:ℂ)*(c*t)^(i.val-1)*(c*1)) • _ = _
  rw [mul_smul_comm,smul_mul_assoc,← smul_sub,scaled_projection,smul_smul,hx]

theorem derivative_cyclic (ht : t ≠ 0) :
    Between (nilResidue D) (scaledResidue D) (fun z => D.P (c*z)) t := by
  unfold Between Residue.Data.P
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact HasDerivAt.fun_sum fun i _ => derivative_one D c ht i

theorem inverse_between {F A B : ℂ → Mat r} (h : Between A B F t) (hd : (F t).det ≠ 0) :
    Between B A (fun s => (F s)⁻¹) t := by
  have hu := isUnit_iff_ne_zero.mpr hd
  apply (inverse_derivative h hd).congr_deriv
  simp only [mul_sub,sub_mul,neg_mul,mul_assoc,mul_nonsing_inv _ hu,mul_one,
    nonsing_inv_mul_cancel_left _ _ hu,neg_sub_neg]

end
end ZilberPink.ArithmeticDerivation
