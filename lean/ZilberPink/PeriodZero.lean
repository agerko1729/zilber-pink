import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ZilberPink.Period

/-!
# Period dimension zero

Variable bases for a fixed flag cannot give spurious period rank.
Differentiate the flag condition in the fixed frame at the center.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology
variable {r d : ℕ}

theorem column_mem_step (a : Fin r → ℤ) (B : Mat r) (j : Fin r) :
    (fun i => B i j) ∈ step a B (a j) := by
  refine ⟨Pi.single j 1, ?_, Matrix.mulVec_single_one B j⟩
  intro i hi
  have hne : i ≠ j := by
    intro heq
    subst i
    exact hi (le_refl (a j))
  simp [hne]

theorem mem_step_iff (a : Fin r → ℤ) (B : Mat r) (h : IsUnit B.det) (p : ℤ) (v : Vec r) :
    v ∈ step a B p ↔ ∀ i, ¬ p ≤ a i → (B⁻¹).mulVec v i = 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩ i hi
    rw [Matrix.mulVec_mulVec, B.nonsing_inv_mul h, Matrix.one_mulVec]
    exact hu i hi
  · intro hv
    refine ⟨(B⁻¹).mulVec v, hv, ?_⟩
    rw [Matrix.mulVec_mulVec, B.mul_nonsing_inv h, Matrix.one_mulVec]

/-- Every linear equation on a germ holds on its tangent vectors. -/
theorem derivative_annihilated (f : Vec d → Vec r) (q : Vec r)
    (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0)
    (heq : ∀ᶠ t in 𝓝 (0 : Vec d), ∑ i, q i * f t i = 0) (v : Vec d) :
    ∑ i, q i * fderiv ℂ (fun t => f t i) 0 v = 0 := by
  have hd : HasFDerivAt (fun t => ∑ i, q i * f t i)
      (∑ i, q i • fderiv ℂ (fun t => f t i) 0) 0 :=
    HasFDerivAt.fun_sum (fun i _ => (hf i).hasFDerivAt.const_mul (q i))
  have hz : (fun t => ∑ i, q i * f t i) =ᶠ[𝓝 (0 : Vec d)] (fun _ => (0 : ℂ)) := heq
  have ht := (hd.congr_of_eventuallyEq hz.symm).fderiv
  have hv := congrArg (fun T : Vec d →L[ℂ] ℂ => T v) ht.symm
  simpa using hv

/-- A fixed filtration forces every derivative of an adapted column
into its original step, even along a changing holomorphic frame. -/
theorem tangent_of_fixed_flag (a : Fin r → ℤ) (B : Vec d → Mat r)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (hb : (B 0).det ≠ 0)
    (hfixed : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ p, step a (B t) p = step a (B 0) p)
    (v : Vec d) (j : Fin r) :
    (fun i => tangent B v i j) ∈ step a (B 0) (a j) := by
  have hunit : IsUnit (B 0).det := isUnit_iff_ne_zero.mpr hb
  apply (mem_step_iff a (B 0) hunit _ _).mpr
  intro i hi
  apply derivative_annihilated (fun t l => B t l j) (((B 0)⁻¹) i)
    (fun l => (ha l j).differentiableAt) _ v
  refine hfixed.mono ?_
  intro t ht
  have hm := column_mem_step a (B t) j
  rw [ht] at hm
  exact (mem_step_iff a (B 0) hunit _ _).mp hm i hi

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r)

theorem period_zero_of_fixed_flags (Z : Set X)
    (heq : ∀ i, ∀ x ∈ Z, ∀ y ∈ Z, x ∈ V.patch i → y ∈ V.patch i →
      ∀ p, step V.label (V.H i x) p = step V.label (V.H i y) p) :
    maxRank r (V.periodTest Z) = 0 := by
  classical
  apply Nat.findGreatest_eq_zero_iff.mpr
  rintro k hk _ ⟨i, f, B, _, hF, hB, hinj⟩
  obtain ⟨h0, h0Z⟩ := hF.self_of_nhds
  obtain ⟨hb, hflags⟩ := hB.flags.self_of_nhds
  have he : ∀ᶠ t in 𝓝 (0 : Vec k), ∀ p, step V.label (B t) p = step V.label (B 0) p := by
    refine (hF.and hB.flags).mono ?_
    rintro t ⟨⟨hti, htZ⟩, _, hft⟩ p
    exact (hft p).trans ((heq i _ htZ _ h0Z hti h0 p).trans (hflags p).symm)
  have h := hinj (fun _ => 1) (tangent_of_fixed_flag V.label B hB.analytic hb he _)
  exact one_ne_zero (congrFun h ⟨0, hk⟩)

theorem period_zero_at_point (x : X) : maxRank r (V.periodTest {x}) = 0 :=
  period_zero_of_fixed_flags V {x} (by rintro i y rfl z rfl _ _ p; rfl)

end ZilberPink.Coordinates
