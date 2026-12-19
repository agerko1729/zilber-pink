import ZilberPink.ABRGrowth
import ZilberPink.ArcSheet

/-!
# Uniform gauge estimates in a fixed interior marking
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Jets
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) {x i : X}

include hs

theorem near_weil_bound (hi : x ∈ V.patch i) :
    ∃ U : ℝ, 1 ≤ U ∧ M.Near x (fun y => ∀ j, (weilForm V.weight V.label (V.Q i) (V.H i y) j j).re ≤ U) := by
  let D := fun y j => (weilForm V.weight V.label (V.Q i) (V.H i y) j j).re
  have h (j : Fin r) : ContinuousAt (fun t => D (M.value t) j) (M.point x) := by
    have h' (l : Fin r) := V.continuousAt_torusOperator hs hi Complex.I l j
    unfold D weilForm
    simp only [Matrix.mul_apply]
    exact Complex.continuous_re.continuousAt.comp_of_eq
      (tendsto_finsetSum _ (fun l _ => (continuousAt_const.mul (h' l)).tendsto)) rfl
  let U := 1 + ‖D x‖
  refine ⟨U,le_add_of_nonneg_right (norm_nonneg _),?_⟩
  apply (M.eventually_point_iff x (fun t => ∀ j, D (M.value t) j ≤ U)).mp
  apply eventually_all.mpr
  intro j
  have hh : D x j < U := ((le_abs_self _).trans (norm_le_pi_norm (D x) j)).trans_lt
    (lt_add_of_pos_left _ zero_lt_one)
  exact ((h j).tendsto.eventually (gt_mem_nhds hh)).mono fun _ ha => ha.le

theorem near_gauge_bound (hi : x ∈ V.patch i) :
    ∃ K : ℝ, 1 < K ∧ M.Near x (fun y => y ∈ V.patch i ∧
      ∀ k C : ℝ, K ≤ k → 1 ≤ C → ∀ (G : Set (Mat r)) (hG : 1 ∈ G) (d : ℕ) (e : PolynomialGauge G d),
        QuotientGauge V.weight V.label (V.Q i) (V.H i y) e → BoundedGauge e hG (k^(C*(d:ℝ)))) := by
  obtain ⟨U,hU,hu⟩ := V.near_weil_bound hs hi
  obtain ⟨D,hD,h⟩ := gauge_growth (V.Q i)
  refine ⟨max 2 (D*U^5),lt_of_lt_of_le one_lt_two (le_max_left _ _),
    ((V.openPatch _ _ hi).and hu).mono ?_⟩
  rintro y ⟨hy,hd⟩
  refine ⟨hy,fun k C hk hC G hG d e he => (h _ _ _ (V.polarized i y hy) _ hU hd G hG d e he).mono ?_⟩
  have hk' : 1 ≤ k := one_le_two.trans ((le_max_left _ _).trans hk)
  refine (pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans hk) d).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hk' (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)

end
end ZilberPink.Coordinates.Variation
