import ZilberPink.AAYMarking
import ZilberPink.AAXLog

/-!
# The logarithmic differential in an arithmetic patch

The exponential and the comparison frame convert the derivative
of the logarithm into fixed polynomial rows on the prime tangent
space. This conversion stays injective near the limit.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

open NormedSpace
open scoped Matrix.Norms.Frobenius

structure GroupLog (w : ℤ) (a : Fin r → ℤ) where
  K : Mat r → Mat r
  analytic : AnalyticAt ℂ K 1
  identity : K 1 = 0
  inverse : ∀ᶠ T in 𝓝 1, exp (K T) = T
  detects : ∀ᶠ T in 𝓝 1, ∀ B : Mat r, ∀ hB : B.det ≠ 0,
    T ∈ pointGroup w a B ↔ K T ∈ lieSpace (rational_pointGroup w a B hB)

theorem exists_groupLog (w : ℤ) (a : Fin r → ℤ) : Nonempty (GroupLog w a) := by
  obtain ⟨K,ha,h₀,_,he⟩ := Tensor.exists_pointGroup_log r (MatrixWords.characterDegree w a)
  exact ⟨⟨K,ha,h₀,he.mono fun _ h => h.1,he.mono fun _ h => h.2 w a le_rfl⟩⟩

variable (K : GroupLog V.weight V.label)

def logMark := K.K ∘ D.marking

theorem logMark_zero : D.logMark K (D.graph x) = 0 := by
  rw [logMark,Function.comp_apply,D.marking_one,K.identity]

theorem logMark_analytic : AnalyticAt ℂ (D.logMark K) (D.graph x) :=
  K.analytic.comp_of_eq D.marking_analytic D.marking_one

theorem exp_logMark : ∀ᶠ w in 𝓝 (D.graph x), exp (D.logMark K w) = D.marking w :=
  (D.marking_one ▸ D.marking_analytic.continuousAt.tendsto).eventually K.inverse

theorem logMark_derivative : ∀ᶠ w in 𝓝 (D.graph x),
    fderiv ℂ D.marking w = (fderiv ℂ exp (D.logMark K w)).comp (fderiv ℂ (D.logMark K) w) := by
  have hi : exp ∘ D.logMark K =ᶠ[𝓝 (D.graph x)] D.marking := D.exp_logMark K
  filter_upwards [hi.eventuallyEq_nhds,(D.logMark_analytic K).eventually_analyticAt] with w he h
  rw [← he.fderiv_eq]
  exact fderiv_comp _ (exp_analytic _).differentiableAt h.differentiableAt

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}

theorem logarithmic_factor (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∃ (A : Matrix (Fin (r*r)) (Fin ν) (JetRing ν)) (R : Vec ν → Mat r →L[ℂ] Vec (r*r)),
      LowMatrix I u (fun _ => A) ∧ ContinuousAt R (D.graph x) ∧
      ∀ {z : ℕ → Vec ν} (N : Locus.MaximalSystem I u z), Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)) →
      (∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) → RepresentsBase (L := L) w) →
      ∀ᶠ a in (I : Filter ℕ), Function.Injective (R (z a)) ∧ ∀ v ∈ PrimeChart.zariskiTangent (N.prime a) (z a),
        R (z a) (fderiv ℂ (D.logMark K) (z a) v) = (A.map (eval (z a))).mulVec v := by
  obtain ⟨A,B,hA,_,h⟩ := D.polynomial_connection
  let C := D.comparisonFrame
  let μ := ContinuousLinearMap.mul ℂ (Mat r)
  let R := fun w => eval w B • (framePack r).toContinuousLinearMap.comp
    ((μ (C w)).comp (fderiv ℂ exp (D.logMark K w)))
  have hR : ContinuousAt R (D.graph x) :=
    B.continuous_eval.continuousAt.smul (continuousAt_const.clm_comp
      ((μ.continuous.continuousAt.comp D.comparisonFrame_analytic.continuousAt).clm_comp
        ((exp_analytic _).fderiv.continuousAt.comp (D.logMark_analytic K).continuousAt)))
  have he (w) (T) : R w T = eval w B • framePack r (C w * fderiv ℂ exp (D.logMark K w) T) := rfl
  have hi : Function.Injective (R (D.graph x)) := by
    have hne := (h.self_of_nhds D.near_represents.self).1
    have hc := isUnit_iff_ne_zero.mpr D.near_marking_mul.self_of_nhds.1
    have hd : fderiv ℂ exp (0 : Mat r) = ContinuousLinearMap.id ℂ (Mat r) := hasFDerivAt_exp_zero.fderiv
    intro S T hST
    rw [he,he,D.logMark_zero,hd,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply] at hST
    have hh := (framePack r).injective (smul_right_injective _ hne hST)
    exact (Matrix.nonsing_inv_mul_cancel_left _ _ hc).symm.trans
      ((congrArg ((C (D.graph x))⁻¹ * ·) hh).trans (Matrix.nonsing_inv_mul_cancel_left _ _ hc))
  refine ⟨A,R,lowMatrix_of_entries hu (fun i j => lowHeight_const hu (hA i j)),hR,?_⟩
  intro z N hz hr
  filter_upwards [D.marking_differential N hz hr,hz.eventually (D.logMark_derivative K),hz.eventually h,hr,
    hz.eventually (hR (ContinuousLinearMap.isOpen_injective.mem_nhds hi))]
    with a hf hd ha hb hi
  refine ⟨hi,fun v hv => ?_⟩
  have hc := (ha (hb.self_of_nhds (N.chart a).center_mem)).2
  rw [he,← ContinuousLinearMap.comp_apply,← hd,hf v hv,hc,Matrix.smul_mulVec]

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
