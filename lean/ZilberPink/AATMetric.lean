import ZilberPink.LocalTensors
import ZilberPink.SmoothCover

/-!
# Uniform comparison of the Hodge norm with coordinates in a marking
-/

namespace ZilberPink.Coordinates.Variation

open Filter Tensor
open scoped Topology ComplexOrder

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i x : X} {f : Vec d → X}

theorem pair_lower_on_plot (hf : M.Plot f) (hi : f 0 ∈ V.patch i) (m k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝 0,
      ∀ v, IntegralVec v → Balanced V.weight V.label (V.H i (f t)) v →
        ‖v‖^2 * ε ≤ (pair m k (V.Q i) v v).re := by
  let P := ((V.Q i).map (algebraMap ℚ ℂ)).transpose
  let C := fun t => torusOperator V.weight V.label (V.H i (f t)) Complex.I
  let A := fun t => rho m k (P * C t)
  obtain ⟨δ,hδ,hpatch,ha⟩ := V.exists_ball_torusOperator hf hi
  let U : Set (Vec d) := Metric.ball 0 δ
  have hc (j l : Fin r) : ContinuousOn (fun t => (P * C t) j l) U := by
    change ContinuousOn (fun t => ∑ b, P j b * C t b l) U
    exact continuousOn_finsetSum _ fun b _ => continuousOn_const.mul (ha Complex.I b l).continuousOn
  have hp : (A 0).PosDef := rho_posDef m k (weil_posDef (V.polarized i _ hi))
  obtain ⟨ε,he,hb⟩ := MetricCompact.quadratic_lower_bound hp
  have hU : U ∈ 𝓝 (0 : Vec d) := Metric.ball_mem_nhds _ hδ
  have hA : Tendsto A (𝓝 0) (𝓝 (A 0)) := tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mpr fun l => (rho_continuousOn m k hc j l).continuousAt hU
  refine ⟨ε,he,?_⟩
  filter_upwards [hA.eventually hb,hU] with t ht hU' v hv hv'
  have hw : (rho m k (C t)).mulVec v = v :=
    hv'.weil_fixed (V.polarized i _ (hpatch _ hU')).basis
  have h := ht v
  change ‖v‖^2 * ε ≤ (dotProduct (star v) ((rho m k (P * C t)).mulVec v)).re at h
  rw [rho_mul,← Matrix.mulVec_mulVec,hw,hv.real,
    show P = ((V.Q i).map (algebraMap ℚ ℂ)).transpose from rfl,rho_transpose,
    Matrix.dotProduct_transpose_mulVec] at h
  exact h

private theorem uniform_norm_bound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (x : ℝ) (H : ℕ), x^2 * ε ≤ (H : ℝ)^2 → x ≤ (C * H : ℕ) := by
  obtain ⟨C,hC⟩ := exists_nat_ge (max 1 (1 / ε))
  have h₁ : 1 ≤ (C : ℝ) := (le_max_left _ _).trans hC
  have h₂ : 1 ≤ (C : ℝ)^2 * ε := (div_le_iff₀ he).mp
    (((le_max_right _ _).trans hC).trans (by nlinarith only [h₁]))
  refine ⟨C,by exact_mod_cast h₁,fun x H h => ?_⟩
  have hs : x^2 ≤ ((C * H : ℕ) : ℝ)^2 := by
    apply le_of_mul_le_mul_right _ he
    calc
      _ ≤ (H : ℝ)^2 := h
      _ ≤ (H : ℝ)^2 * ((C : ℝ)^2 * ε) := le_mul_of_one_le_right (sq_nonneg _) h₂
      _ = _ := by rw [Nat.cast_mul]; ring
  nlinarith only [hs,Nat.cast_nonneg (α := ℝ) (C * H)]

variable [IrreducibleSpace X]

theorem near_pair_bound (hs : M.Smooth) (hi : x ∈ V.patch i) (m k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ M.Near x (fun y => ∀ v, IntegralVec v → Balanced V.weight V.label (V.H i y) v →
      ∀ H : ℕ, (pair m k (V.Q i) v v).re ≤ (H : ℝ)^2 → ‖v‖ ≤ (C * H : ℕ)) := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨ε,he,h⟩ := V.pair_lower_on_plot A.plot (A.center.symm ▸ hi) m k
  obtain ⟨C,hC,hb⟩ := uniform_norm_bound he
  refine ⟨C,hC,A.near_of_eventually ?_⟩
  filter_upwards [h] with t ht v hv hv' H hh
  exact hb _ _ ((ht v hv hv').trans hh)

end ZilberPink.Coordinates.Variation
