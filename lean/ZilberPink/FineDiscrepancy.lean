import ZilberPink.FineUniform
import ZilberPink.HorizontalJetConnection

/-!
# Discrepancy on the entire arithmetic return sheet

Choose the polynomial scale from the negligible displacement.
It works before choosing the test degree or order.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


include P hu hy in
theorem discrepancy_negligible : NegligibleNorm I u g (fun a => 1 - D.marking (z a)) := by
  have hc : NegligibleNorm I u g (fun a => (D.graph ∘ y) a - z a) := (negligibleNorm_vec hu).mpr P.close
  have ht := D.germAnalytic_graph.continuousAt.tendsto.comp hy
  apply (negligibleNorm_analytic hu ht hc D.marking_analytic).congr
  have h := (M.eventually_point_iff x (fun t => D.marking (D.graph (M.value t)) = 1)).mpr D.near_graph_one
  filter_upwards [hy.eventually h] with a ha
  exact congrArg (· - D.marking (z a)) ha

include hu hy in
theorem exists_fine_discrepancy :
    ∃ κ, g < κ ∧ ∀ j : Fin (Locus.dimension P.N.s) ↪ Fin ν, ∀ C : ℝ,
      ∀ᶠ a in (I : Filter ℕ), ∀ w, P.N.OverFine κ j a w → ‖1-D.marking w‖ ≤ Real.exp (-C * fineScale u κ a) := by
  obtain ⟨κ,hκ,h⟩ := (P.discrepancy_negligible hu hy).exists_fineScale hu.2
  obtain ⟨K,U,hU,hK⟩ := D.marking_analytic.hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨κ,hκ,fun j C => ?_⟩
  apply Locus.MaximalSystem.eventually_on_fine
  intro w hw
  have ht := P.limit hu hy
  have h' := tendsto_of_negligible_coords hu ht ((negligibleNorm_vec hu).mp (hw.negligible hu hκ))
  filter_upwards [ht.eventually hU,h'.eventually hU,h (C+1),hw.displacement hu hκ (C+1),
    (tendsto_fineScale hu.2 (hu.1.trans_lt hκ)).eventually (eventually_ge_atTop (K:ℝ))] with a hz hw h hd hk
  let k := fineScale u κ a
  have hb := (hK.dist_le_mul _ hw _ hz).trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
  rw [dist_comm,dist_eq_norm] at hb
  have he : 1+(K:ℝ) ≤ Real.exp k := by linarith only [hk,Real.add_one_le_exp k]
  calc
    _ ≤ ‖1 - D.marking (z a)‖ + ‖D.marking (z a) - D.marking (w a)‖ := by
      simpa only [dist_eq_norm] using dist_triangle 1 (D.marking (z a)) (D.marking (w a))
    _ ≤ (1+(K:ℝ))*Real.exp (-(C+1)*k) := by rw [add_mul,one_mul]; exact add_le_add h hb
    _ ≤ Real.exp k * Real.exp (-(C+1)*k) := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold k; ring

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
