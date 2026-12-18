import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Integral vectors of bounded length near a positive definite form

Positivity gives a uniform lower bound on the compact unit sphere
that persists for nearby matrices. Rescaling bounds the norm of
every vector in a fixed sublevel set. Finitely many integral vectors
lie in this norm ball. Only the central matrix has to be Hermitian.
-/

namespace ZilberPink.MetricCompact

open Filter Set
open scoped Topology Matrix ComplexOrder

variable {I : Type*} [Fintype I]

/-- Real part of the quadratic form of a complex matrix. -/
noncomputable def quadratic (M : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (star v ⬝ᵥ M.mulVec v).re

private theorem quadratic_scale (M : Matrix I I ℂ) (v : I → ℂ) (a : ℝ) :
    quadratic M ((a : ℂ) • v) = a ^ 2 * quadratic M v := by
  simp [quadratic, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.mul_re, pow_two, mul_assoc]

/-- Uniform positive lower bound relative to the squared supremum norm. -/
theorem quadratic_lower_bound {M : Matrix I I ℂ} (hM : M.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ B in 𝓝 M, ∀ v : I → ℂ, ‖v‖ ^ 2 * ε ≤ quadratic B v := by
  let U := Metric.sphere (0 : I → ℂ) 1
  have hu : IsCompact U := isCompact_sphere _ _
  have hq : Continuous (fun p : Matrix I I ℂ × (I → ℂ) => quadratic p.1 p.2) :=
    Complex.continuous_re.comp (continuous_snd.star.dotProduct
      (continuous_fst.matrix_mulVec continuous_snd))
  have hc : Continuous (quadratic M) := hq.comp (continuous_const.prodMk continuous_id)
  have hp (v : I → ℂ) (hv : v ∈ U) : 0 < quadratic M v := by
    have hn : v ≠ 0 := by
      rintro rfl
      simp [U] at hv
    exact (Complex.lt_def.mp (hM.dotProduct_mulVec_pos hn)).1
  obtain ⟨a, ha, hlow⟩ := hu.exists_forall_le' hc.continuousOn hp
  obtain ⟨ε, he, hea⟩ := exists_between ha
  have hb : ∀ᶠ B in 𝓝 M, ∀ v ∈ U, ε < quadratic B v := by
    apply hu.eventually_forall_of_forall_eventually
    intro v hv
    exact hq.continuousAt.eventually (lt_mem_nhds (hea.trans_le (hlow v hv)))
  refine ⟨ε, he, ?_⟩
  filter_upwards [hb] with B hB
  intro v
  by_cases h : v = 0
  · simp [h, quadratic]
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hn' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    let u := (‖v‖ : ℂ)⁻¹ • v
    have hu' : u ∈ U := by simp [u, U, norm_smul, hn]
    have hv : (‖v‖ : ℂ) • u = v := by simp [u, smul_smul, hn']
    calc
      ‖v‖ ^ 2 * ε ≤ ‖v‖ ^ 2 * quadratic B u :=
        mul_le_mul_of_nonneg_left (hB u hu').le (sq_nonneg _)
      _ = quadratic B v := by rw [← quadratic_scale, hv]

/-- Bounded integral vectors form a finite subset of the coordinate space. -/
theorem finite_integral_norm_le (R : ℝ) :
    {v : I → ℂ | (∀ i, ∃ n : ℤ, (n : ℂ) = v i) ∧ ‖v‖ ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_int_gt R
  let T := (fun n : ℤ => (n : ℂ)) '' Icc (-N) N
  have ht : T.Finite := (finite_Icc _ _).image _
  apply (Set.Finite.pi' (fun _ : I => ht)).subset
  rintro v ⟨hi, hv⟩ i
  obtain ⟨n, hn⟩ := hi i
  refine ⟨n, ?_, hn⟩
  have hb : |(n : ℝ)| ≤ (N : ℝ) := by
    rw [← Complex.norm_intCast, hn]
    exact (norm_le_pi_norm v i).trans (hv.trans hN.le)
  change -N ≤ n ∧ n ≤ N
  exact_mod_cast abs_le.mp hb

/-- A single finite set of integral vectors contains every integral vector
of bounded quadratic value near the center, within the given parameter set. -/
theorem finite_integral_near {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X}
    {A : X → Matrix I I ℂ} (hc : ∀ i j, ContinuousWithinAt (fun x => A x i j) S x₀)
    (hp : (A x₀).PosDef) (c : ℝ) :
    ∃ F : Finset (I → ℂ), (∀ v ∈ F, ∀ i, ∃ n : ℤ, (n : ℂ) = v i) ∧
      ∀ᶠ x in 𝓝[S] x₀, ∀ v : I → ℂ, (∀ i, ∃ n : ℤ, (n : ℂ) = v i) →
        (star v ⬝ᵥ (A x).mulVec v).re ≤ c → v ∈ F := by
  obtain ⟨ε, he, hb⟩ := quadratic_lower_bound hp
  have ht : Tendsto A (𝓝[S] x₀) (𝓝 (A x₀)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hc i)
  have hf := finite_integral_norm_le (I := I) (max 1 (c / ε))
  refine ⟨hf.toFinset, fun _ hv => (hf.mem_toFinset.mp hv).1, ?_⟩
  filter_upwards [ht.eventually hb] with x hx
  intro v hi hv
  refine hf.mem_toFinset.mpr ⟨hi, ?_⟩
  have hsq : ‖v‖ ^ 2 ≤ c / ε := (le_div_iff₀ he).mpr ((hx v).trans hv)
  rcases le_total ‖v‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  · have h' : ‖v‖ ≤ ‖v‖ ^ 2 := by
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left h (norm_nonneg v)
    exact (h'.trans hsq).trans (le_max_right _ _)

end ZilberPink.MetricCompact
