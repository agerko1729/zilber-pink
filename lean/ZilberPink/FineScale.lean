import ZilberPink.AAVNorm

/-!
# Choosing a polynomial scale before the jet degree and order
-/

namespace ZilberPink.Precision

open Filter
open scoped Topology
noncomputable section

variable {l : Filter ℕ} {u : ℕ → ℕ} {g κ : ℝ}


def fineScale (u : ℕ → ℕ) (κ : ℝ) (a : ℕ) : ℝ := (u a:ℝ)^κ
def fineRadius (u : ℕ → ℕ) (κ : ℝ) (a : ℕ) : ℝ :=
  Real.exp (-fineScale u κ a * Real.log (fineScale u κ a))

theorem tendsto_fineScale (hu : Tendsto u l atTop) (hκ : 0 < κ) : Tendsto (fineScale u κ) l atTop :=
  (tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop.comp hu)

theorem polynomial_fineScale (hu : Tendsto u l atTop) :
    ∃ c : ℕ, ∀ᶠ a in l, fineScale u κ a ≤ (u a:ℝ)^c := by
  obtain ⟨c,hc⟩ := exists_nat_ge κ
  refine ⟨c,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with a ha
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha) hc

theorem fineRadius_le (hu : Tendsto u l atTop) (hκ : 0 < κ) (C B : ℝ) :
    ∀ᶠ a in l, B * fineRadius u κ a ≤ Real.exp (-C * fineScale u κ a) := by
  have hk := tendsto_fineScale hu hκ
  filter_upwards [hk.eventually (eventually_ge_atTop (max B 0)),
    (Real.tendsto_log_atTop.comp hk).eventually (eventually_ge_atTop (C+1))] with a hb hl
  let k := fineScale u κ a
  have h₀ : 0 ≤ k := (le_max_right _ _).trans hb
  have hB : B ≤ Real.exp k := ((le_max_left _ _).trans hb).trans (by linarith [Real.add_one_le_exp k])
  change B * Real.exp (-k * Real.log k) ≤ Real.exp (-C*k)
  apply le_trans (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  change C+1 ≤ Real.log k at hl
  linarith only [mul_le_mul_of_nonneg_left hl h₀]

theorem negligible_fineRadius (hu : 0 ≤ g ∧ Tendsto u l atTop) (hκ : g < κ) (B : ℝ) :
    NegligibleNorm l u g (fun a => B * fineRadius u κ a) := by
  refine ⟨κ,hκ,?_⟩
  filter_upwards [fineRadius_le hu.2 (hu.1.trans_lt hκ) 1 |B|] with a h
  simpa only [Complex.norm_real,norm_norm,Real.norm_eq_abs,abs_abs,abs_mul,abs_of_pos (Real.exp_pos _),
    neg_one_mul,fineScale,fineRadius] using h

theorem NegligibleNorm.exists_fineScale {E : Type} [NormedAddCommGroup E] {f : ℕ → E}
    (h : NegligibleNorm l u g f) (hu : Tendsto u l atTop) :
    ∃ κ, g < κ ∧ ∀ C : ℝ, ∀ᶠ a in l, ‖f a‖ ≤ Real.exp (-C * fineScale u κ a) := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨κ,hκ,hκ'⟩ := exists_between hr
  refine ⟨κ,hκ,fun C => ?_⟩
  filter_upwards [h,hu.eventually (eventually_gt_atTop 0),
    (tendsto_fineScale hu (sub_pos.mpr hκ')).eventually (eventually_ge_atTop C)] with a h ha hb
  have ht : 0 < (u a:ℝ) := by exact_mod_cast ha
  have hh : ‖f a‖ ≤ Real.exp (-((u a:ℝ)^r)) := by simpa using h
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  unfold fineScale at hb ⊢
  rw [neg_mul,neg_le_neg_iff,← sub_add_cancel r κ,Real.rpow_add ht]
  exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg ht.le _)

end
end ZilberPink.Precision
