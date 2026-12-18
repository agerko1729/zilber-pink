import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Basic

/-!
# Evaluating an analytic germ on continuous functions

On any compact parameter space the same convergence radius works
for the pointwise power series with the supremum norm.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Function
open scoped Topology

noncomputable section

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] {n : ℕ}

omit [CompactSpace K] [NormedSpace ℂ E] in
private theorem eval_update [DecidableEq (Fin n)] (v : Fin n → C(K, E))
    (i : Fin n) (a : C(K, E)) (x : K) :
    (fun j => update v i a j x) = update (fun j => v j x) i (a x) := by
  funext j
  by_cases hj : j = i
  · subst j; rw [update_self, update_self]
  · rw [update_of_ne hj, update_of_ne hj]

private def pointwiseMap (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) :
    MultilinearMap ℂ (fun _ : Fin n => C(K, E)) C(K, F) where
  toFun v := ⟨fun x => L (fun i => v i x), L.cont.comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i a b := by
    ext x
    change L (fun j => update v i (a + b) j x) =
      L (fun j => update v i a j x) + L (fun j => update v i b j x)
    simp only [eval_update, ContinuousMap.add_apply, L.map_update_add]
  map_update_smul' v i c a := by
    ext x
    change L (fun j => update v i (c • a) j x) = c • L (fun j => update v i a j x)
    simp only [eval_update, ContinuousMap.smul_apply, L.map_update_smul]

private theorem pointwise_bound (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F)
    (v : Fin n → C(K, E)) : ‖pointwiseMap L v‖ ≤ ‖L‖ * ∏ i, ‖v i‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  refine (L.le_opNorm (fun i => v i x)).trans ?_
  gcongr with i
  exact (v i).norm_coe_le_norm x

private def pointwiseSeries (p : FormalMultilinearSeries ℂ E F) :
    FormalMultilinearSeries ℂ C(K, E) C(K, F) :=
  fun n => (pointwiseMap (K := K) (p n)).mkContinuous ‖p n‖ (pointwise_bound (K := K) (p n))

/-- Composition by an analytic germ is analytic on a ball in the space
of continuous functions, uniformly in the compact parameter space. -/
theorem exists_analytic_pointwise [CompleteSpace F] {f : E → F} (hf : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ f (Metric.closedBall 0 r) ∧
      ∀ (K : Type) [TopologicalSpace K] [CompactSpace K],
        ∃ H : C(K, E) → C(K, F), ∀ g, ‖g‖ ≤ r →
          AnalyticAt ℂ H g ∧ ∀ x : K, H g x = f (g x) := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, _, hr, hR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
  have emb {A : Type} [NormedAddCommGroup A] {a : A} (ha : ‖a‖ ≤ r) :
      a ∈ Metric.eball 0 R := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_le_ofReal ha).trans_lt hR
  refine ⟨r, ENNReal.ofReal_pos.mp hr, fun x hx => hp.analyticAt_of_mem (emb (by simpa using hx)), ?_⟩
  intro K _ _
  let q := pointwiseSeries (K := K) p
  have hle : p.radius ≤ q.radius := FormalMultilinearSeries.radius_le_of_le
    (fun n => MultilinearMap.mkContinuous_norm_le _ (norm_nonneg (p n)) _)
  refine ⟨q.sum, fun g hg => ?_⟩
  have hx : g ∈ Metric.eball 0 q.radius := lt_of_lt_of_le (emb hg) (hp.r_le.trans hle)
  refine ⟨q.analyticOnNhd g hx, fun x => ?_⟩
  have he := (ContinuousMap.evalCLM ℂ x).hasSum (q.hasSum hx)
  have hh := hp.hasSum (emb ((g.norm_coe_le_norm x).trans hg))
  rw [zero_add] at hh
  exact he.unique hh

end
end ZilberPink.Coordinates.Weierstrass
