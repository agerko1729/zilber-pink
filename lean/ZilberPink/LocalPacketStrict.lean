import ZilberPink.LocalPacketSource
import ZilberPink.LocalPacketGenerators
import ZilberPink.KummerDeep

/-!
# Eisenstein approximation with a varying prime and field

A single power bounds the absolute field degree,
generator log heights and the logarithm of the
rational integer defining the local congruence.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation

private theorem input_bounds {U D A : ℝ} (hU : 1 ≤ U) (hD : 5*U^2 ≤ D) (hA : A ≤ U)
    {k : ℕ} (hk : (k:ℝ) ≤ Real.exp U) :
    2*(k:ℝ)^2 ≤ Real.exp D ∧ (k:ℝ)^2 * (A * Real.exp (A*(2*U))) ≤ Real.exp D := by
  have hp : 2 ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
  have hp' : A ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
  have hK : (k:ℝ)^2 ≤ Real.exp (2*U) := by
    rw [two_mul,Real.exp_add,← pow_two]
    gcongr
  constructor
  · refine (mul_le_mul hp hK (sq_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith only [hU,hD]
  · calc
      _ ≤ (k:ℝ)^2 * (Real.exp U * Real.exp (U*(2*U))) := by gcongr
      _ ≤ Real.exp (2*U) * (Real.exp U * Real.exp (U*(2*U))) := by gcongr
      _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]; nlinarith only [hU,hD]

open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_strict_eisenstein (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ b e δ : ℝ, 0 < b ∧ 0 < δ ∧ b < e ∧ δ+e < κ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ m : ℕ,
      2*fineScale u b a ≤ m → (m:ℝ) ≤ 10*fineScale u b a →
        ∀ (E : CoeffField) [NumberField E], Gaussian.field ≤ E →
          (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a → Generated E (fineScale u δ a) →
          ∀ (P : Ideal (𝓞 E)), P.IsPrime → ∀ k : ℕ, 0 < k → (k:ℝ) ≤ Real.exp (fineScale u δ a) →
            (k:𝓞 E) ∈ P → ∃ (z : ℂ) (H : ℝ), 0 ≤ H ∧ (m+2:ℕ)+H ≤ fineScale u e a ∧
              Source P k (m+2) z H ∧ ‖x a 0-z‖ < fineRadius u κ a := by
  obtain ⟨b,hb,hb',h⟩ := exists_deeper hu hm hi hk
  obtain ⟨c,hc,hc'⟩ := exists_between hb'
  obtain ⟨e,he,he'⟩ := exists_between hc'
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  have hκ := tendsto_fineScale hu.2 (hu.1.trans_lt hk)
  let δ := min (c/3) ((κ-e)/2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδc : δ*2 < c := by dsimp [δ]; linarith [min_le_left (c/3) ((κ-e)/2)]
  have hδe : δ+e < κ := by dsimp [δ]; linarith [min_le_right (c/3) ((κ-e)/2)]
  refine ⟨b,e,δ,hb,hδ,hc.trans he,hδe,?_⟩
  filter_upwards [h,hx,hv.eventually (eventually_ge_atTop 1),hv.eventually (scale_loss (13*(8+C)) hc),
    hv.eventually (scale_loss 10 hc'),hv.eventually (scale_loss 18 he),
    hv.eventually (scale_loss 5 hδc),
    (Real.tendsto_log_atTop.comp hκ).eventually (eventually_ge_atTop 1)] with a h hx hu hb' hd he' hv' hk' m hm hm' E hE hG hF hf P hP l hl hl' hh
  let B := fineScale u b a
  let D := fineScale u c a
  let k := fineScale u κ a
  have hB : 1 ≤ B := Real.one_le_rpow hu hb.le
  have hBD : B ≤ D := Real.rpow_le_rpow_of_exponent_le hu hc.le
  have hk₀ : 0 ≤ k := Real.rpow_nonneg (zero_le_one.trans hu) _
  have hL : 10*D ≤ fineDepth u κ a := hd.trans (le_mul_of_one_le_right hk₀ hk')
  have hm'' : ((m:ℝ)+3)*(8+‖x a 0‖) ≤ D := calc
    _ ≤ (13*B)*(8+C) := by
      refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
      change (m:ℝ) ≤ 10*B at hm'
      linarith
    _ ≤ D := by rw [mul_right_comm]; exact hb'
  have ht := (Real.exp_le_exp.mpr (neg_le_neg hBD)).trans h.1
  let U := fineScale u δ a
  have hU : 1 ≤ U := Real.one_le_rpow hu hδ.le
  have hvv : 5*U^2 ≤ D := by
    rw [Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_two] at hv'
    exact hv'
  obtain ⟨hK,hK'⟩ := input_bounds hU hvv hF hl'
  obtain ⟨z,hz,hz'⟩ := exists_rounded_at_depth hm'' (zero_le_one.trans hB) hm hL ht h.2 hG hP
    hl hh (hf.integralSpan (zero_le_one.trans hU)) hK hK'
  refine ⟨z,17*D,by linarith,?_,hz,by simpa only [fineDepth,fineRadius,neg_mul] using hz'⟩
  change 18*D ≤ fineScale u e a at he'
  push_cast
  linarith [degree_le_D hm'']

end
end ZilberPink.Precision.LineApprox.LocalPacket
