import ZilberPink.ClosedFamilyContinuityTrace
import ZilberPink.MUBased

/-! A full reference variation determines the marked Hodge splitting of any other realization of the same type. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

local notation "Qc" => Q.map (algebraMap ℚ ℂ)
local notation "cc" => starRingEnd ℂ

variable {B C T : Mat r}

private theorem circle_derivative :
    HasDerivAt (torusFlow w a B Complex.I) (Complex.I • grade w a B) 0 := by
  rw [← torusFlow_deriv_I]
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (torusFlow_analyticAt w a B Complex.I 0 i j).differentiableAt.hasDerivAt

theorem commutes_difference (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (h : ∀ t ≠ 0, torusOperator w a B t * T * (torusOperator w a B t)⁻¹ =
      torusOperator w a C t * T * (torusOperator w a C t)⁻¹) :
    (grade w a C - grade w a B) * T = T * (grade w a C - grade w a B) := by
  let f := torusFlow w a B Complex.I
  let g := torusFlow w a C Complex.I
  have hf : HasDerivAt f (Complex.I • grade w a B) 0 := circle_derivative
  have hg : HasDerivAt g (Complex.I • grade w a C) 0 := circle_derivative
  have hi : HasDerivAt (fun t => f (-t)) (-(Complex.I • grade w a B)) 0 := by
    simpa only [comp_def,neg_one_smul] using hf.scomp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (neg_zero.symm)
  have he (t : ℝ) : f (-t) * g t * T = T * (f (-t) * g t) := by
    have h' : f t*T*(f t)⁻¹ = g t*T*(g t)⁻¹ := h _ (Complex.exp_ne_zero _)
    have hf : f (-t) = (f t)⁻¹ := by
      simp only [f,torusFlow,Complex.ofReal_neg,neg_mul,Complex.exp_neg,torusOperator_inverse _ _ hB (Complex.exp_ne_zero _)]
    have hu : IsUnit (f t).det := isUnit_iff_ne_zero.mpr (torus_invertible _ _ _ hB (torusOperator_mem _ _ _ hB (Complex.exp_ne_zero _)))
    have hv : IsUnit (g t).det := isUnit_iff_ne_zero.mpr (torus_invertible _ _ _ hC (torusOperator_mem _ _ _ hC (Complex.exp_ne_zero _)))
    rw [hf]
    simpa only [mul_assoc,nonsing_inv_mul_cancel_left _ _ hu,nonsing_inv_mul _ hv,mul_one] using
      congrArg (fun A => (f t)⁻¹ * A * g t) h'.symm
  have hh : HasDerivAt (fun t => f (-t) * g t) (Complex.I • (grade w a C - grade w a B)) 0 := by
    simpa only [neg_zero,show f 0 = 1 from torusFlow_zero w a B hB Complex.I,
      show g 0 = 1 from torusFlow_zero w a C hC Complex.I,one_mul,mul_one,smul_sub,sub_eq_neg_add,smul_add,smul_neg] using hi.fun_mul hg
  have ht := (hh.mul_const T).unique ((hh.const_mul T).congr_of_eventuallyEq (.of_forall he))
  rw [Matrix.smul_mul,Matrix.mul_smul] at ht
  exact smul_right_injective _ Complex.I_ne_zero ht

theorem parts_eq_of_grade (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    (he : grade w a C = grade w a B) : parts a C = parts a B := by
  have h : align a (parts a C) (parts a B) = 1 := by
    symm
    apply sub_eq_zero.mp
    rw [align_defect hB hC]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => ?_
    rw [parts_cross_grade hB hC (Finset.ne_of_mem_erase hq).symm,he,sub_self,mul_zero,zero_mul,smul_zero]
  have hh := (splits_parts hC).parts_align hB (by rw [h,det_one]; exact one_ne_zero)
  simpa only [h,one_mul] using hh.symm

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V U : Variation M r} {hs : M.Smooth} {z : X}

theorem equal_marked_splitting (h : V.LoopMap U z LinearMap.id) (hw : V.weight = U.weight)
    (ha : V.label = U.label) (hV : V.FullMonodromyLie hs z)
    (hB : Polarized V.weight V.label (V.Q z) B) (hC : Polarized V.weight V.label (V.Q z) C)
    (ht : hodgeTorus V.weight V.label B ⊆ V.genericGroup z)
    (hj : ∀ t ≠ 0, HodgeSum.block (torusOperator V.weight V.label B t) (torusOperator U.weight U.label C t) ∈
      (V.directSum U hw).genericGroup z) : parts V.label C = parts V.label B := by
  let A := grade V.weight V.label B
  let F := grade V.weight V.label C
  let D := F - A
  have hc (T : Mat r) (hT : T ∈ V.loopSpan z) : D*T=T*D := by
    apply commutes_difference hB.basis hC.basis
    intro t ht
    simpa only [LinearMap.id_apply,←hw,←ha] using (h.equivariant hw hs (hj t ht) hT).2
  have hf := hV.torus_le hB.basis ht
  have he := grading_difference_selfadjoint hB hC (show D = F-A from rfl)
    (hc _ (V.algebraicMonodromy_le_loopSpan z (hf (torusOperator_mem _ _ _ hB.basis Complex.I_ne_zero))))
  have hg : A ∈ derivedSpan (V.algebraicMonodromy z) := by
    rw [(V.monodromy_ideal hs z).2.2]
    exact lieSpace_mono (rational_pointGroup _ _ _ hB.basis) (V.rational_algebraicMonodromy z)
      (pointGroup_le _ _ _ (V.rational_algebraicMonodromy z) hf) (grade_mem_lie _ _ _ hB.basis)
  have hv : (A*D).trace = 0 := derived_trace (fun T hT => hc T (V.lie_le_loopSpan z hT)) hg
  have hh : (D*D).trace=0 := by
    have h₁ : (A*A).trace=(F*F).trace := (grade_traces hB.basis hC.basis).2
    rw [show F=A+D by simp [D],add_mul,mul_add,mul_add,trace_add,trace_add,trace_add,trace_mul_comm D A,hv,add_zero,zero_add] at h₁
    exact add_eq_left.mp h₁.symm
  exact parts_eq_of_grade hB hC (sub_eq_zero.mp (eq_zero_of_selfadjoint_trace (weil_posDef hB) he hh))

end
end ZilberPink.Coordinates.ClosedFamily
