import ZilberPink.ProjectPacketData

/-!
# Uniform specialization depth for a moderate parameter
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec 1}

theorem uniform_turn (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (m : ℕ) (D : ℝ),
      0 < D ∧ 32 ≤ fineDepth u κ a ∧ Real.exp (-(fineDepth u κ a/4)) ≤ ‖turn (x a 0) (x a 0)‖ ∧
      Data m (turn (x a 0) (x a 0)) (Real.exp (-(2*fineDepth u κ a))) (Real.exp D) ∧
      ∀ (E : CoeffField) (h : ℕ), (Module.finrank ℚ E:ℝ) ≤ fineScale u ε a →
        ((m+2:ℕ):ℝ)*(1+h) ≤ 2*((m+2:ℕ)+17*D) →
          (Module.finrank ℚ E:ℝ)*(m+2:ℕ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) := by
  obtain ⟨b,hb,hb',h⟩ := exists_deeper hu hm hi hk
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hb' hk)
  obtain ⟨e,he,he'⟩ := exists_between hc'
  have hκ := hu.1.trans_lt hk
  have hbc := (le_max_left b g).trans_lt hc
  let ε := (κ-e)/(2+κ)
  have hε : 0 < ε := div_pos (sub_pos.mpr he') (by linarith)
  have hpow : ε + e + ε = κ*(1-ε) := by
    have hne : 2+κ ≠ 0 := by linarith
    unfold ε
    field_simp
    ring
  have hv := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hu.2
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,hm 0 c ((le_max_right _ _).trans_lt hc),hv.eventually (eventually_ge_atTop 1),
    hv.eventually (scale_loss 54 hbc),hv.eventually (scale_loss 10 hc'),hv.eventually (scale_loss 36 he),
    (Real.tendsto_log_atTop.comp (tendsto_fineScale hu.2 hκ)).eventually (eventually_ge_atTop 1)]
    with a h ht ha hh hd hb' hk'
  change (1:ℝ) ≤ u a at ha
  let B := fineScale u b a
  let D := fineScale u c a
  let t := x a 0
  let m := ⌈2*B⌉₊
  have hB : 1 ≤ B := Real.one_le_rpow ha hb.le
  have hm : 2*B ≤ m := Nat.le_ceil _
  have hD : ((m:ℝ)+3)*(8+‖turn t t‖) ≤ D := calc
    _ ≤ (6*B)*9 := by
      refine mul_le_mul ?_ (by linarith [turn_small t]) (by positivity) (by positivity)
      unfold m
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*B by positivity)]
    _ = 54*B := by ring
    _ ≤ D := hh
  have hL : 10*D ≤ fineDepth u κ a := hd.trans (le_mul_of_one_le_right (Real.rpow_nonneg (by positivity) _) hk')
  have hd' := degree_le_D hD
  have hLD : 32 ≤ fineDepth u κ a := by linarith
  have ht' : Real.exp (-D) ≤ ‖turn t t‖ := by
    unfold turn
    split_ifs with hh
    · exact (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le ha hbc.le))).trans h.1
    rw [Real.exp_neg,norm_inv]
    exact inv_anti₀ (by linarith) ht
  refine ⟨m,D,by linarith,hLD,(Real.exp_le_exp.mpr (by linarith)).trans ht',
    data_turn hD (zero_le_one.trans hB) hm hL ht' hLD h.2,fun E H hE hH => ?_⟩
  have h₁ : ((m+2:ℕ):ℝ)*(1+H) ≤ fineScale u e a := hH.trans (by
    change 36*D ≤ fineScale u e a at hb'
    push_cast
    linarith)
  have h₂ : (H:ℝ)+(u a:ℝ)^ε ≤ (1+(H:ℝ))*(u a:ℝ)^ε := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_rpow ha hε.le) (Nat.cast_nonneg (α:=ℝ) H)]
  calc
    _ ≤ (Module.finrank ℚ E:ℝ)*(m+2:ℕ)*((1+(H:ℝ))*(u a:ℝ)^ε) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = (Module.finrank ℚ E:ℝ)*(((m+2:ℕ):ℝ)*(1+H))*(u a:ℝ)^ε := by ring
    _ ≤ fineScale u ε a * fineScale u e a * (u a:ℝ)^ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul hE h₁ (by positivity) (by unfold fineScale; positivity)) (by positivity)
    _ = _ := by
      unfold fineScale
      rw [← Real.rpow_add (zero_lt_one.trans_le ha),← Real.rpow_add (zero_lt_one.trans_le ha),hpow,
        Real.rpow_mul (Nat.cast_nonneg _)]

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
