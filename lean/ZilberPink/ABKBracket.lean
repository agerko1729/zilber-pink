import ZilberPink.RealLieArc
import ZilberPink.EADerived

/-!
# Differentiating a two-group commutator inclusion

First vary the second argument and then the first. The resulting
bracket lies in the Lie algebra of the target group.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {G H : Set (Mat r)}

private noncomputable def flow (X : Mat r) (z : ℂ) : Mat r := exp (z • X)

private theorem flow_analytic (X : Mat r) : AnalyticAt ℂ (flow X) 0 :=
  (exp_analytic _).comp (analyticAt_id.fun_smul analyticAt_const)

private theorem flow_deriv (X : Mat r) : HasDerivAt (flow X) X 0 := by
  simpa only [flow, zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const X (0 : ℂ)

private theorem flow_neg (X : Mat r) (z : ℂ) : flow (-X) z = (flow X z)⁻¹ := by
  rw [flow, smul_neg, Matrix.exp_neg, flow]

private theorem adjoint_sub_mem (hG : RationalGroup G)
    (h : ∀ A ∈ G, ∀ B ∈ G, A * B * A⁻¹ * B⁻¹ ∈ H)
    {A Y : Mat r} (ha : A ∈ G) (hy : Y ∈ lie G) : A * Y * A⁻¹ - Y ∈ lie H := by
  let f := fun z : ℂ => A * flow Y z * A⁻¹ * flow (-Y) z
  have hu := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hG.det_ne ha))
  have hf : AnalyticAt ℂ f 0 :=
    ((analyticAt_const.fun_mul (flow_analytic Y)).fun_mul analyticAt_const).fun_mul (flow_analytic (-Y))
  have hd : HasDerivAt f (A * Y * A⁻¹ - Y) 0 := by
    have ht := (((flow_deriv Y).const_mul A).mul_const A⁻¹).fun_mul (flow_deriv (-Y))
    simpa only [f, flow, zero_smul, exp_zero, one_mul, mul_one, hu, sub_eq_add_neg] using ht
  refine ⟨f, by simp only [f, flow, zero_smul, exp_zero, mul_one, hu], ?_, fun i j => ?_⟩
  · refine Eventually.of_forall fun z => ?_
    unfold f
    rw [flow_neg]
    exact h A ha _ (hG.exp_smul_mem hy z)
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact ⟨(p.analyticAt _).comp hf, (p.hasFDerivAt.comp_hasDerivAt 0 hd).deriv⟩

theorem derivedSpan_le_of_commutator (hG : RationalGroup G) (hH : RationalGroup H)
    (h : ∀ A ∈ G, ∀ B ∈ G, A * B * A⁻¹ * B⁻¹ ∈ H) : derivedSpan G ≤ lieSpace hH := by
  apply Submodule.span_le.mpr
  rintro _ ⟨X, hx, Y, hy, rfl⟩
  let f := fun z : ℂ => flow X z * Y * flow (-X) z - Y
  have hm (z : ℂ) : f z ∈ lieSpace hH := by
    unfold f
    rw [flow_neg]
    exact adjoint_sub_mem hG h (hG.exp_smul_mem hx z) hy
  have hd : HasDerivAt f (X * Y - Y * X) 0 := by
    have ht := (((flow_deriv X).mul_const Y).fun_mul (flow_deriv (-X))).sub_const Y
    simpa only [f, flow, zero_smul, exp_zero, one_mul, mul_one, mul_neg, sub_eq_add_neg] using ht
  apply (lieSpace hH).closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero
  exact Eventually.of_forall fun z => (lieSpace hH).smul_mem _ ((lieSpace hH).sub_mem (hm _) (hm _))

end ZilberPink.Coordinates.RationalGroup
