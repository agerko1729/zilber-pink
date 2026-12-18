import ZilberPink.TensorOrbit
import ZilberPink.HodgeMetric
import ZilberPink.MetricCompact

/-!
# Local finiteness for integral tensors of bounded self-pairing

Along a plot the Weil operator varies continuously even if the chosen
Hodge basis does not. For tensors with equal Hodge indices, the positive
Hermitian square norm equals the bilinear self-pairing. A single finite
set of lattice vectors therefore suffices throughout a neighborhood.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology ComplexOrder

namespace Tensor

variable {r m k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
variable {Q : Matrix (Fin r) (Fin r) ℚ} {v : Word r m k → ℂ}

theorem Balanced.weil_fixed (hv : Balanced w a B v) (hB : B.det ≠ 0) :
    (rho m k (torusOperator w a B Complex.I)).mulVec v = v :=
  (unit_circle_fixed_iff w a hB v).mpr hv _ Complex.norm_I

theorem pair_pos (hB : Polarized w a Q B) (hv : IntegralVec v) (hne : v ≠ 0)
    (hb : Balanced w a B v) : 0 < pair m k Q v v := by
  have h := pair_pos_of_fixed m k (weil_posDef hB) hne (hb.weil_fixed hB.basis)
  rwa [hv.real] at h

end Tensor

namespace Variation

open Tensor

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
variable (V : Variation M r) {i : X} {f : Vec d → X}

/-- Uniform finiteness with respect to both the plot point and the
tensor. It suffices to bound the self-pairing from above. -/
theorem finite_balanced_near (hf : M.Plot f) (hi : f 0 ∈ V.patch i)
    (m k : ℕ) (c : ℝ) :
    ∃ F : Finset (Word r m k → ℂ), ∀ᶠ t in 𝓝 (0 : Vec d),
      ∀ u, IntegralVec u → Balanced V.weight V.label (V.H i (f t)) u →
        (pair m k (V.Q i) u u).re ≤ c → u ∈ F := by
  let P := ((V.Q i).map (algebraMap ℚ ℂ)).transpose
  let C := fun t => torusOperator V.weight V.label (V.H i (f t)) Complex.I
  let A := fun t => rho m k (P * C t)
  obtain ⟨ε, hε, hpatch, ha⟩ := V.exists_ball_torusOperator hf hi
  let U : Set (Vec d) := Metric.ball 0 ε
  have hc (j l : Fin r) : ContinuousOn (fun t => (P * C t) j l) U := by
    change ContinuousOn (fun t => ∑ b, P j b * C t b l) U
    apply continuousOn_finsetSum
    intro b _
    exact continuousOn_const.mul (ha Complex.I b l).continuousOn
  have hp : (A 0).PosDef := rho_posDef m k (weil_posDef (V.polarized i _ hi))
  obtain ⟨F, _, hF⟩ := MetricCompact.finite_integral_near (A := A)
    (fun j l => rho_continuousOn m k hc j l 0 (Metric.mem_ball_self hε)) hp c
  have hU : U ∈ 𝓝 (0 : Vec d) := Metric.ball_mem_nhds _ hε
  rw [nhdsWithin_eq_nhds.mpr hU] at hF
  refine ⟨F, ?_⟩
  filter_upwards [hF, hU] with t ht hU'
  intro u hu hb he
  apply ht u hu
  have hw : (rho m k (C t)).mulVec u = u :=
    hb.weil_fixed (V.polarized i _ (hpatch _ hU')).basis
  change (dotProduct (star u) ((rho m k (P * C t)).mulVec u)).re ≤ c
  rw [rho_mul, ← Matrix.mulVec_mulVec, hw, hu.real,
    show P = ((V.Q i).map (algebraMap ℚ ℂ)).transpose from rfl, rho_transpose,
    Matrix.dotProduct_transpose_mulVec]
  exact he

/-- Near a plotting origin only finitely many copies of the given
line detector can witness containment in the reference point group. -/
theorem finite_detectors_near (hf : M.Plot f) {j x : X}
    (hj : f 0 ∈ V.patch j) (hx : x ∈ V.patch i) (b : LineDetector (V.markedGroup i x)) :
    ∃ F : Finset (Word r b.m b.k → ℂ), (∀ u ∈ F, IntegralVec u) ∧
      ∀ᶠ t in 𝓝 (0 : Vec d), (f t ∈ V.transported i (V.markedGroup i x) ↔
        ∃ u ∈ F, Balanced V.weight V.label (V.H j (f t)) u) := by
  classical
  obtain ⟨F, hF⟩ := V.finite_balanced_near hf hj b.m b.k (pair b.m b.k (V.Q i) b.v b.v).re
  refine ⟨F.filter (· ∈ copies (V.Q i) (V.Q j) b.v),
    fun u hu => integral_of_copy b.integral (Finset.mem_filter.mp hu).2, ?_⟩
  filter_upwards [hF, hf.eventually_of_near (V.openPatch j _ hj)] with t ht hpatch
  rw [V.mem_transported_iff_tensor hx hpatch b]
  constructor
  · rintro ⟨u, hu, hb⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨?_, hu⟩, hb⟩
    exact ht _ (integral_of_copy b.integral hu) hb (le_of_eq (congrArg Complex.re (pair_of_copy hu)))
  · rintro ⟨u, hu, hb⟩
    exact ⟨u, (Finset.mem_filter.mp hu).2, hb⟩

end Variation
end ZilberPink.Coordinates
