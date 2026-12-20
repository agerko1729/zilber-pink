import ZilberPink.ScottLogDerivative

/-! The arithmetic logarithmic derivative of a rational group point lies in its arc Lie algebra. -/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Tensor ScottLog
noncomputable section

variable {r : ℕ} {A : Mat r} {G : Set (Mat r)} (δ : ArithmeticDerivation)

theorem logMatrix_mem (hG : RationalGroup G) (hA : A ∈ G) : δ.logMatrix A ∈ lieSpace hG := by
  obtain ⟨D⟩ := exists_lineDetector hG
  obtain ⟨hd,c,hc,he⟩ := (D.detects A).mp hA
  have hv (i) : δ (D.v i) = 0 := by
    obtain ⟨n,hn⟩ := D.integral i
    rw [←hn]
    exact δ.kills (by simpa using isAlgebraic_algebraMap (A:=ℂ) (n:ℚ))
  let T := expFlow (δ.logMatrix A)
  have h (i) : Realizes δ (fun t => (rho D.m D.k (T t * A)).mulVec D.v i) ((rho D.m D.k A).mulVec D.v i) :=
    Realizes.sum Finset.univ fun j => (Realizes.tensor (Realizes.flow hd) i j).mul (Realizes.const (hv j))
  refine (D.mem_lieSpace_iff hG _).mpr ⟨c⁻¹ * δ c, fun i => ?_⟩
  have hh := (h i).2.const_mul c⁻¹
  have ht (t : ℝ) : c⁻¹ * (rho D.m D.k (T t * A)).mulVec D.v i = (rho D.m D.k (T t)).mulVec D.v i := by
    rw [rho_mul,←Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ hc]
  rw [he,Pi.smul_apply,smul_eq_mul,δ.leibniz,hv,smul_zero,zero_add,smul_eq_mul] at hh
  simpa only [ht,mul_comm (D.v i) (δ c),mul_assoc] using hh

end
end ZilberPink.ArithmeticDerivation
