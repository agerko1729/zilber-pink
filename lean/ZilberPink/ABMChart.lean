import ZilberPink.ABMScale

/-!
# Separated samples in arbitrary charts

A nonzero coordinate is the reciprocal of a coordinate
in another standard chart. Applying separation there
bounds the original coordinate from above.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Precision Separation MvPolynomial
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {j : Fin n}

theorem SeparatedTests.chart_bound {Z : Subvariety X} {b : X} {u : ℕ} {A : ℝ}
    (hb : M.SeparatedTests Z u A b) (hj : M.rep b j ≠ 0)
    (ht : MvPolynomial.X j ∈ tests (Fin n) u) (i : Fin n) :
    ‖M.chart j b i‖ ≤ Real.exp A := by
  by_cases hi : M.rep b i = 0
  · change ‖M.rep b i / M.rep b j‖ ≤ _
    rw [hi,zero_div,norm_zero]
    exact (Real.exp_pos _).le
  have hn : MvPolynomial.X j ∉ M.chartIdeal i (Z : Set X) := by
    intro h
    have he := (M.mem_chartIdeal _ _ _).mp h b hb.1 hi
    rw [eval_X] at he
    exact div_ne_zero hj hi he
  have hh := hb.2 i hi _ ht hn
  rw [eval_X] at hh
  have he := one_div_le_one_div_of_le (Real.exp_pos _) hh
  change ‖M.rep b i / M.rep b j‖ ≤ _
  change 1 / ‖M.rep b j / M.rep b i‖ ≤ 1 / Real.exp (-A) at he
  simpa only [one_div,← norm_inv,inv_div,Real.exp_neg,inv_inv] using he

variable {I : Ultrafilter ℕ} {u v : ℕ → ℕ} {Z : ℕ → Subvariety X} {b y : ℕ → X} {c d : ℕ} {g : ℝ}

theorem baseSamples_move_of_power_scale (hu : Tendsto u (I : Filter ℕ) atTop)
    (hb : ∀ᶠ a in (I : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a:ℝ)^c) (b a))
    (hj : ∀ᶠ a in (I : Filter ℕ), M.rep (b a) j ≠ 0)
    (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.rep (y a) j ≠ 0)
    (he : ∀ i, Negligible I u c (fun a => M.chart j (b a) i - M.chart j (y a) i))
    (hg : (c:ℝ) ≤ g) (hd : 0 < d) (hv : ∀ᶠ a in (I : Filter ℕ), u a ≤ v a ∧ v a ≤ u a^d) :
    M.BaseSamples I v g j Z y := by
  have hc : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
  have hm (i : Fin n) : Moderate I u c (fun a => M.chart j (b a) i) := by
    intro t ht
    filter_upwards [hb,hj,(lowHeight_X hu j).eventually_tests,hu.eventually (eventually_ge_atTop 1)]
      with a ha hj hx hu'
    refine (ha.chart_bound hj hx i).trans (Real.exp_le_exp.mpr ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu') ht.le
  exact ((baseSamples_of_separated hu hb hj).move ⟨hc,hu⟩ hg hm hy he).of_power_scale (hc.trans hg) hd hv

end
end ZilberPink.Coordinates.ProjectiveModel
