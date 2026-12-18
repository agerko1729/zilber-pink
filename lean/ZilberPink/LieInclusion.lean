import Mathlib.Analysis.SpecialFunctions.Complex.Log
import ZilberPink.CircleLine
import ZilberPink.HodgeGrading
import ZilberPink.LieFlow
import ZilberPink.OrbitConstancy
import ZilberPink.RealArc

/-!
# Containment of point groups from their Lie algebras

Through each element of the Hodge torus there passes a real
one-parameter subgroup. Its velocity belongs to the arc Lie algebra
of the point group. Inclusion of Lie algebras forces these entire
flows to belong to the target group. If the target already contains
the weight scalars, the circle flow alone suffices.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ) (B : Mat r)

/-- A real flow in the Hodge torus, with complex logarithmic parameter `q`. -/
noncomputable def torusFlow (q : ℂ) (x : ℝ) : Mat r :=
  torusOperator w a B (Complex.exp ((x : ℂ) * q))

private noncomputable def rate (q : ℂ) (p : ℤ) : ℂ :=
  (p : ℂ) * q + ((w - p : ℤ) : ℂ) * star q

private theorem flow_entry (q : ℂ) (x : ℝ) (i j : Fin r) :
    torusFlow w a B q x i j =
      ∑ l, Complex.exp ((x : ℂ) * rate w q (a l)) * (B i l * B⁻¹ l j) := by
  let z := Complex.exp ((x : ℂ) * q)
  have he (p : ℤ) : z ^ p * (star z) ^ (w - p) = Complex.exp ((x : ℂ) * rate w q p) := by
    simp only [z, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      ← Complex.exp_int_mul, ← Complex.exp_add, rate]
    congr 1
    ring
  change SplitAnalytic.op a B (fun p => z ^ p * (star z) ^ (w - p)) i j = _
  rw [SplitAnalytic.op_entry]
  simp only [he]

theorem torusFlow_analyticAt (q : ℂ) (x : ℝ) (i j : Fin r) :
    AnalyticAt ℝ (fun t => torusFlow w a B q t i j) x := by
  simp_rw [flow_entry]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply AnalyticAt.fun_mul _ analyticAt_const
  exact analyticAt_cexp.restrictScalars.comp ((Complex.ofRealCLM.analyticAt x).fun_mul analyticAt_const)

theorem torusFlow_zero (hB : B.det ≠ 0) (q : ℂ) : torusFlow w a B q 0 = 1 := by
  simp only [torusFlow, Complex.ofReal_zero, zero_mul, Complex.exp_zero, torusOperator_one _ _ _ hB]

theorem torusFlow_add (hB : B.det ≠ 0) (q : ℂ) (x y : ℝ) :
    torusFlow w a B q (x + y) = torusFlow w a B q x * torusFlow w a B q y := by
  simp only [torusFlow, Complex.ofReal_add, add_mul, Complex.exp_add, torusOperator_mul _ _ _ hB]

theorem torusFlow_deriv_mem (hB : B.det ≠ 0) (q : ℂ) :
    (fun i j => deriv (fun t => torusFlow w a B q t i j) 0) ∈ lie (pointGroup w a B) := by
  apply (rational_pointGroup w a B hB).real_deriv_mem_lie (torusFlow_zero w a B hB q)
    _ (torusFlow_analyticAt w a B q 0)
  exact Eventually.of_forall fun _ => torus_le_pointGroup w a B
    (torusOperator_mem w a B hB (Complex.exp_ne_zero _))

/-- Velocity of the Hodge circle. -/
theorem torusFlow_deriv_I :
    (fun i j => deriv (fun t => torusFlow w a B Complex.I t i j) 0) = Complex.I • grade w a B := by
  have he (p : ℤ) : rate w Complex.I p = Complex.I * ((2 * p - w : ℤ) : ℂ) := by
    simp only [rate, Complex.star_def, Complex.conj_I, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have hd (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
    simpa only [id_eq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const c).cexp).comp_ofReal
  funext i j
  have h : HasDerivAt (fun t => torusFlow w a B Complex.I t i j)
      (∑ l, rate w Complex.I (a l) * (B i l * B⁻¹ l j)) 0 := by
    simp_rw [flow_entry]
    exact HasDerivAt.fun_sum fun l _ => (hd _).mul_const _
  rw [h.deriv]
  change _ = Complex.I * SplitAnalytic.op a B (fun p => ((2 * p - w : ℤ) : ℂ)) i j
  rw [SplitAnalytic.op_entry, Finset.mul_sum]
  simp only [he, mul_assoc]

theorem grade_mem_lie (hB : B.det ≠ 0) : grade w a B ∈ lie (pointGroup w a B) := by
  have h := torusFlow_deriv_mem w a B hB Complex.I
  rw [torusFlow_deriv_I] at h
  simpa only [smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul] using
    smul_mem_lie Complex.I⁻¹ h

variable {w a B} {G : Set (Mat r)}

/-- Lie containment implies group containment for a Hodge point
group as the source and any rational group as the target. -/
theorem RationalGroup.pointGroup_subset_of_lie (hG : RationalGroup G) (hB : B.det ≠ 0)
    (h : lie (pointGroup w a B) ⊆ lie G) : pointGroup w a B ⊆ G := by
  apply pointGroup_le _ _ _ hG
  rw [hodgeTorus_eq_range _ _ _ hB]
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  let q := Complex.log z
  have ht := hG.mem_of_flow (torusFlow_zero w a B hB q) (torusFlow_add w a B hB q)
    (fun i j => (torusFlow_analyticAt w a B q 0 i j).differentiableAt)
    (h (torusFlow_deriv_mem w a B hB q)) 1
  simpa only [torusFlow, Complex.ofReal_one, one_mul, q, Complex.exp_log hz] using ht

/-- The reference torus supplies the weight scalars. Membership of
the circle grading in the Lie algebra then detects the whole group. -/
theorem RationalGroup.grade_mem_iff (hG : RationalGroup G) (hB : B.det ≠ 0)
    {D : Mat r} (hD : D.det ≠ 0) (hT : hodgeTorus w a D ⊆ G) :
    grade w a B ∈ lie G ↔ pointGroup w a B ⊆ G := by
  constructor
  · intro hg
    apply pointGroup_le _ _ _ hG
    apply torus_le_of_circle w a hD hB hG hT
    intro z hz hs
    have hn := (norm_one_iff_star_inv z).mpr ⟨hz, hs⟩
    have he : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
      simpa only [hn, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
    have hv : (fun i j => deriv (fun t => torusFlow w a B Complex.I t i j) 0) ∈ lie G := by
      rw [torusFlow_deriv_I]
      exact smul_mem_lie Complex.I hg
    have h := hG.mem_of_flow (torusFlow_zero w a B hB Complex.I)
      (torusFlow_add w a B hB Complex.I)
      (fun i j => (torusFlow_analyticAt w a B Complex.I 0 i j).differentiableAt) hv z.arg
    simpa only [torusFlow, he] using h
  · intro h
    exact lieSpace_mono (rational_pointGroup w a B hB) hG h (grade_mem_lie w a B hB)

/-- Nested point groups of equal Lie dimension coincide, even for
different weights or labelings in the common marking. -/
theorem pointGroup_eq_of_finrank_eq {v : ℤ} {b : Fin r → ℤ} {D : Mat r}
    (hB : B.det ≠ 0) (hD : D.det ≠ 0) (hle : pointGroup w a B ⊆ pointGroup v b D)
    (he : Module.finrank ℂ (lieSpace (rational_pointGroup w a B hB)) =
      Module.finrank ℂ (lieSpace (rational_pointGroup v b D hD))) :
    pointGroup w a B = pointGroup v b D := by
  have h1 := rational_pointGroup w a B hB
  have h2 := rational_pointGroup v b D hD
  have h := Submodule.eq_of_le_of_finrank_eq (lieSpace_mono h1 h2 hle) he
  exact Set.Subset.antisymm hle (h1.pointGroup_subset_of_lie hD h.ge)

end ZilberPink.Coordinates
