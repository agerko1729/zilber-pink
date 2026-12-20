import ZilberPink.DirichletDistanceNorm
import ZilberPink.DirichletDual
import ZilberPink.MLAdjoint

/-!
# Bounded traces against a positive adjoint control integral matrices
-/

namespace ZilberPink.Coordinates

open Matrix Energy.Dirichlet Set
open scoped ComplexOrder Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ}

private theorem entry_le (T : Mat r) (i j : Fin r) : ‖T i j‖ ≤ ‖T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [TraceDistance.norm_sq,← Energy.Hermitian.frobeniusSq_trace]
  exact Finset.single_le_sum (f := fun p : Fin r × Fin r => ‖T p.1 p.2‖^2) (fun _ _ => _root_.sq_nonneg _)
    (Finset.mem_univ (i,j))

theorem finite_integral_dual_trace {H : Mat r} (h : H.PosDef) (c : ℝ) :
    {e : RationalChange r | e.integral ∧ ∃ B, Dual H e.l B ∧ (e.l * B).trace.re ≤ c}.Finite := by
  let R := ‖H⁻¹‖ * (1 + H.trace.re^2 * |c|)
  let f := fun (e : RationalChange r) (ij : Fin r × Fin r) => e.l ij.1 ij.2
  have hi : Function.Injective f := fun _ _ he => RationalChange.eq_of_left_eq (Matrix.ext fun i j => congrFun he (i,j))
  refine ((MetricCompact.finite_integral_norm_le R).preimage hi.injOn).subset ?_
  rintro e ⟨he,B,hd,hB⟩
  have hu := (isUnit_iff_isUnit_det _).mp h.isUnit
  have ht : (e.l * B).trace.re = Energy.Hermitian.cartanSq H (H*e.l) := by
    rw [hd.eq hu,Energy.Hermitian.cartanSq,conjTranspose_mul,h.isHermitian.eq,← mul_assoc H⁻¹ H,
      nonsing_inv_mul _ hu,one_mul]
    simp only [mul_assoc]
  have hn := TraceDistance.norm_tangent h (H*e.l)
  rw [← ht] at hn
  have hb := hn.trans (mul_le_mul_of_nonneg_left (hB.trans (le_abs_self _)) (_root_.sq_nonneg _))
  have hl : ‖H*e.l‖ ≤ 1 + H.trace.re^2 * |c| := by
    nlinarith only [hb,_root_.sq_nonneg (‖H*e.l‖-1/2)]
  have hm : ‖e.l‖ ≤ R := calc
    _ = ‖H⁻¹ * (H*e.l)‖ := by rw [← mul_assoc,nonsing_inv_mul _ hu,one_mul]
    _ ≤ ‖H⁻¹‖ * ‖H*e.l‖ := norm_mul_le _ _
    _ ≤ R := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  refine ⟨fun ij => he.1 ij.1 ij.2,(pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hm)).mpr ?_⟩
  exact fun ij => (entry_le e.l ij.1 ij.2).trans hm

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {z : X}

def weilDual (z : X) (e : RationalChange r) : Mat r :=
  let C := torusOperator V.weight V.label (V.H z z) Complex.I
  C⁻¹ * e.v * C

theorem dual_weilDual (γ : Path (M.point z) (M.point z)) :
    Dual (weilForm V.weight V.label (V.Q z) (V.H z z)) (V.transportChange γ).l (V.weilDual z (V.transportChange γ)) := by
  let e := V.transportChange γ
  let C := torusOperator V.weight V.label (V.H z z) Complex.I
  let P := ((V.Q z).map (algebraMap ℚ ℂ)).transpose
  have hb := (V.polarized z z (V.covers z)).basis
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr (torus_invertible _ _ _ hb (torusOperator_mem _ _ _ hb Complex.I_ne_zero))
  have hr : e.l.conjTranspose = e.l.transpose := by
    ext i j
    obtain ⟨q,hq⟩ := e.l_rat j i
    simp [←hq]
  have hp : e.l.conjTranspose * P * e.l = P := by
    have ht := (pairing_isometry_iff _ _ _).mp (V.transportChange_isometry γ)
    simpa only [hr,P,transpose_mul,transpose_transpose,mul_assoc] using congrArg transpose ht
  have hh : e.l.conjTranspose * P = P * e.v := by
    simpa only [mul_assoc,e.lv,mul_one] using congrArg (· * e.v) hp
  change (P * C) * (C⁻¹ * e.v * C) = e.l.conjTranspose * (P * C)
  rw [← mul_assoc e.l.conjTranspose,hh]
  simp only [mul_assoc,C.mul_nonsing_inv_cancel_left _ hu]

end Variation
end
end ZilberPink.Coordinates
