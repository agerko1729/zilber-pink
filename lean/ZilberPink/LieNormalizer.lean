import ZilberPink.LieInclusion
import ZilberPink.HodgeLocus
import ZilberPink.RationalNormalizer
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Arc tangents of the normalizer

Differentiating conjugation gives the commutator. Conversely, if
commutation with a matrix preserves the subspace, all derivatives of
its exponential conjugation at zero lie in the subspace. Analyticity
then gives a holomorphic arc in the normalizer. This identification
does not require the subspace to be rational.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r : ℕ} {R : Submodule ℂ (Mat r)} {X Y : Mat r}

/-- Differentiate conjugation by an arc preserving the subspace. -/
theorem commutator_mem_of_lie_normalizer (hX : X ∈ lie (normalizer R)) (hY : Y ∈ R) :
    X * Y - Y * X ∈ R := by
  obtain ⟨f, hf₀, hfm, hf⟩ := hX
  let q : ℂ → Mat r := fun t => t⁻¹ • (f t - 1)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 X) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := (hf i j).1.differentiableAt.hasDerivAt.tendsto_slope_zero
    simpa only [q, Matrix.smul_apply, Matrix.sub_apply, zero_add, (hf i j).2, hf₀] using h
  have hc : ContinuousAt f 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hf i j).1.continuousAt
  have hi : ContinuousAt (fun A : Mat r => A⁻¹) (f 0) := by
    apply continuousAt_matrix_inv
    rw [hf₀, Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have hh : Tendsto (fun t : ℂ => (f t)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, hf₀, inv_one] using
      (hi.comp hc).tendsto.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t => (q t * Y - Y * q t) * (f t)⁻¹)
      (𝓝[≠] 0) (𝓝 (X * Y - Y * X)) := by
    simpa only [mul_one] using ((hq.mul_const Y).sub (hq.const_mul Y)).mul hh
  apply R.closed_of_finiteDimensional.mem_of_tendsto ht
  filter_upwards [hfm.filter_mono nhdsWithin_le_nhds] with t ht
  have he : (q t * Y - Y * q t) * (f t)⁻¹ = t⁻¹ • (f t * Y * (f t)⁻¹ - Y) := by
    unfold q
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_mul_assoc, sub_mul, mul_sub,
      sub_mul, one_mul, mul_one, sub_mul, sub_mul, mul_assoc Y,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1), mul_one]
    congr 1
    abel
  rw [he]
  exact R.smul_mem _ (R.sub_mem (ht.2 Y hY) hY)

section Exponential

open scoped Matrix.Norms.Frobenius
open NormedSpace

private theorem analytic_exp_smul (X : Mat r) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => exp (t • X)) z :=
  (exp_analytic _).comp (analyticAt_id.fun_smul analyticAt_const)

private noncomputable def orbitExp (X Y : Mat r) (z : ℂ) : Mat r :=
  exp (z • X) * Y * exp (z • (-X))

private theorem orbitExp_deriv (X Y : Mat r) (z : ℂ) :
    HasDerivAt (orbitExp X Y) (orbitExp X (X * Y - Y * X) z) z := by
  have h := ((hasDerivAt_exp_smul_const X z).mul_const Y).fun_mul
    (hasDerivAt_exp_smul_const' (-X) z)
  have he : orbitExp X (X * Y - Y * X) z =
      exp (z • X) * X * Y * exp (z • (-X)) +
        exp (z • X) * Y * ((-X) * exp (z • (-X))) := by
    rw [orbitExp, mul_sub, sub_mul]
    simp only [neg_mul, mul_neg, mul_assoc, sub_eq_add_neg]
  rw [he]
  exact h

private theorem orbitExp_mem (h : ∀ Y ∈ R, X * Y - Y * X ∈ R) (hY : Y ∈ R) (z : ℂ) :
    orbitExp X Y z ∈ R := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff R _).mp ?_
  intro f hf
  let p := LinearMap.toContinuousLinearMap f
  let g := fun Y => p ∘ orbitExp X Y
  have ha (u : ℂ) : AnalyticAt ℂ (g Y) u := by
    apply (p.analyticAt _).comp
    exact ((analytic_exp_smul X u).fun_mul analyticAt_const).fun_mul (analytic_exp_smul (-X) u)
  have hd (W : Mat r) : deriv (g W) = g (X * W - W * X) :=
    funext fun t => (p.hasFDerivAt.comp_hasDerivAt t (orbitExp_deriv X W t)).deriv
  have hh (n : ℕ) : ∀ W ∈ R, iteratedDeriv n (g W) 0 = 0 := by
    induction n with
    | zero =>
      intro W hW
      rw [iteratedDeriv_zero]
      change f (orbitExp X W 0) = 0
      simp only [orbitExp, zero_smul, exp_zero, one_mul, mul_one]
      exact (Submodule.mem_dualAnnihilator _).mp hf W hW
    | succ n ih =>
      intro W hW
      rw [iteratedDeriv_succ', hd]
      exact ih _ (h W hW)
  have htop : analyticOrderAt (g Y) 0 = ⊤ := by
    by_contra hn
    obtain ⟨n, hn⟩ := ENat.exists_nat_gt hn
    exact hn.not_ge ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr
      (fun i _ => hh i Y hY))
  exact congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 ha).mp htop) z

/-- Bracket invariance integrates to conjugation by the full complex exponential curve. -/
theorem exp_mem_normalizer (h : ∀ Y ∈ R, X * Y - Y * X ∈ R) (z : ℂ) :
    exp (z • X) ∈ normalizer R := by
  have hu := Matrix.isUnit_exp (z • X)
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero, fun Y hY => ?_⟩
  simpa only [orbitExp, smul_neg, Matrix.exp_neg] using orbitExp_mem h hY z

theorem lie_normalizer_iff :
    X ∈ lie (normalizer R) ↔ ∀ Y ∈ R, X * Y - Y * X ∈ R := by
  refine ⟨fun h _ hY => commutator_mem_of_lie_normalizer h hY, fun h => ?_⟩
  refine ⟨fun t : ℂ => exp (t • X), by simp, Eventually.of_forall (exp_mem_normalizer h), ?_⟩
  intro i j
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have hd : HasDerivAt (fun t : ℂ => exp (t • X)) X 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const X (0 : ℂ)
  exact ⟨(p.analyticAt _).comp (analytic_exp_smul X 0), (p.hasFDerivAt.comp_hasDerivAt 0 hd).deriv⟩

end Exponential

/-- A point group normalizes a rational bracket-closed space containing
its Lie algebra. Use the entire torus flows to pass from Lie inclusion
to group inclusion in the fixed marking. -/
theorem pointGroup_subset_normalizer (hR : RationalSpace R)
    (hbr : ∀ X ∈ R, ∀ Y ∈ R, X * Y - Y * X ∈ R) {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    (hB : B.det ≠ 0) (hlie : lieSpace (rational_pointGroup w a B hB) ≤ R) :
    pointGroup w a B ⊆ normalizer R :=
  (rational_normalizer hR).pointGroup_subset_of_lie hB fun X hX =>
    lie_normalizer_iff.mpr (hbr X (hlie hX))

theorem Variation.markedGroup_subset_normalizer {P : Type} [TopologicalSpace P] {n : ℕ}
    {M : ProjectiveModel P n} (V : Variation M r) {i x : P} (hi : x ∈ V.patch i)
    (hR : RationalSpace R) (hbr : ∀ X ∈ R, ∀ Y ∈ R, X * Y - Y * X ∈ R)
    (hlie : V.chartLieSpace hi ≤ R) : V.markedGroup i x ⊆ normalizer R :=
  pointGroup_subset_normalizer hR hbr (V.polarized i x hi).basis hlie

end ZilberPink.Coordinates
