import ZilberPink.BoxHilbertBand

/-!
# Extracting a radius of subpower logarithmic cost
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Metric
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n}

theorem exists_exponential_ball (hu : Tendsto u (L : Filter ℕ) atTop) {P : ℕ → Vec n → Prop}
    (h : ∀ w : ℕ → Vec n, NegligibleNorm L u 0 (fun a => x a - w a) → ∀ᶠ a in (L : Filter ℕ), P a (w a))
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ r : ℕ → ℕ, Subpower L r u ∧ ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ ball (x a) (C*Real.exp (-(r a:ℝ))), P a w := by
  classical
  let A := fun a (d : ℕ) => ∀ w ∈ ball (x a) (C*Real.exp (-(d:ℝ))), P a w
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ a in (L : Filter ℕ), ∃ d, A a d ∧ (d:ℝ) ≤ (u a:ℝ)^ε := by
    have hk := tendsto_fineScale hu (half_pos hε)
    have hR := negligible_fineRadius ⟨le_rfl,hu⟩ (half_pos hε) C
    filter_upwards [eventually_ball_of_negligible hR h,hk.eventually fineBits_accuracy,
      hk.eventually (fineBits_cost zero_lt_one)] with a ha hacc hbits
    let m := fineBits (fineScale u (ε/2) a)
    have hm : (m:ℝ) ≤ (u a:ℝ)^ε := by
      rw [fineScale,← Real.rpow_mul (Nat.cast_nonneg _),show ε/2*(1+1) = ε by ring] at hbits
      change 3*(m:ℝ)+2 ≤ _ at hbits
      linarith [show 0 ≤ (m:ℝ) from Nat.cast_nonneg _]
    have hd : Real.exp (-(m:ℝ)) ≤ 2/(2:ℝ)^m := by
      rw [Real.exp_neg,div_eq_mul_inv]
      exact (inv_anti₀ (by positivity) (two_pow_le_exp m)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    refine ⟨m,fun w hw => ha w ?_,hm⟩
    exact ball_subset_ball (mul_le_mul_of_nonneg_left (hd.trans hacc.1.le) hC) hw
  let D := fun a => if h : ∃ d, A a d then Nat.find h else 0
  refine ⟨D,(subpower_iff_rpow hu).mpr (fun ε hε => ?_),?_⟩
  · filter_upwards [hb ε hε] with a ha
    obtain ⟨d,hd,he⟩ := ha
    have hh : ∃ d, A a d := ⟨d,hd⟩
    rw [show D a = Nat.find hh from dif_pos hh]
    exact (Nat.cast_le.mpr (Nat.find_min' hh hd)).trans he
  filter_upwards [hb 1 zero_lt_one] with a ha
  obtain ⟨d,hd,-⟩ := ha
  have hh : ∃ d, A a d := ⟨d,hd⟩
  rw [show D a = Nat.find hh from dif_pos hh]
  exact Nat.find_spec hh

theorem moderate_log_radius (hu : Tendsto u (L : Filter ℕ) atTop)
    {r : ℕ → ℕ} (hr : Subpower L r u) : Moderate L u 0 (fun a => ((Real.exp (-(r a:ℝ)))⁻¹ : ℂ)) := by
  intro ε hε
  filter_upwards [(subpower_iff_rpow hu).mp hr ε hε] with a ha
  rw [← Complex.ofReal_inv,Real.exp_neg,inv_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ha

end
end ZilberPink.Precision.Locus
