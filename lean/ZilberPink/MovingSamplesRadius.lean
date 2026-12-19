import ZilberPink.FineScale
import ZilberPink.AAKScale

/-!
# A full sampling ball inside a fine sheet
-/

namespace ZilberPink.Sampling

open Filter Precision
open scoped Topology
noncomputable section

variable {l : Filter ℕ} {u : ℕ → ℕ} {h g κ : ℝ}

theorem sampleRadius_lt_fineRadius (hu : Tendsto u l atTop) (hk : 0 < κ) (hg : κ < g) :
    ∀ᶠ a in l, sampleRadius (u a) g < fineRadius u κ a := by
  have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hg)).tendsto_div_nhds_zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1/κ by positivity))
  filter_upwards [hu.eventually (eventually_gt_atTop 0),(tendsto_natCast_atTop_atTop.comp hu).eventually ht]
    with a ha ht
  let v : ℝ := u a
  have hv : 0 < v := Nat.cast_pos.mpr ha
  have he := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hv _) hk).mp ht
  have hh := mul_lt_mul_of_pos_right he (Real.rpow_pos_of_pos hv κ)
  rw [one_mul,← Real.rpow_add hv,sub_add_cancel] at hh
  change Real.exp (-(v^g)) < Real.exp (-v^κ * Real.log (v^κ))
  rw [Real.exp_lt_exp,Real.log_rpow hv,neg_mul,neg_lt_neg_iff]
  change Real.log v * κ * v^κ < v^g at hh
  linarith only [hh]

theorem exists_sampling_extent (hu : 0 ≤ h ∧ Tendsto u l atTop) (hh : h < κ) (hg : κ < g) :
    ∃ R : ℕ → ℝ, NegligibleNorm l u h R ∧
      ∀ᶠ a in l, sampleRadius (u a) g < R a ∧ R a < fineRadius u κ a := by
  obtain ⟨s,hs,hs'⟩ := exists_between hg
  refine ⟨fun a => sampleRadius (u a) s,?_,?_⟩
  · apply (negligible_sampleRadius (hh.trans hs)).congr
    exact .of_forall fun a => by simp only [Real.norm_eq_abs,sampleRadius,abs_of_pos (Real.exp_pos _)]
  filter_upwards [hu.2.eventually (eventually_gt_atTop 1),sampleRadius_lt_fineRadius hu.2 (hu.1.trans_lt hh) hs]
    with a ha ht
  refine ⟨?_,ht⟩
  unfold sampleRadius
  rw [Real.exp_lt_exp,neg_lt_neg_iff]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast ha) hs'

end
end ZilberPink.Sampling
