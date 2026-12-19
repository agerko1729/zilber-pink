import ZilberPink.KummerFinite
import ZilberPink.KummerDeep

/-!
# Strict fine returns with a prescribed Eisenstein congruence

The center is bounded at the chosen complex
embedding. A whole range of degrees works and
the exponents are independent of the cover.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_strict_eisenstein (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ b e : ℝ, 0 < b ∧ b < e ∧ e < κ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ m : ℕ,
      2*fineScale u b a ≤ m → (m:ℝ) ≤ 10*fineScale u b a →
        ∃ (q : Polynomial ℤ) (z : ℂ), q.natDegree < m+2 ∧ (perturbed (m+2) q).eval 0 < 0 ∧
          size (perturbed (m+2) q) ≤ fineScale u e a ∧
            (poly (perturbed (m+2) q)).eval z = 0 ∧ ‖x a 0-z‖ < fineRadius u κ a := by
  obtain ⟨b,hb,hb',h⟩ := exists_deeper hu hm hi hk
  obtain ⟨c,hc,hc'⟩ := exists_between hb'
  obtain ⟨e,he,he'⟩ := exists_between hc'
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  have hκ := tendsto_fineScale hu.2 (hu.1.trans_lt hk)
  refine ⟨b,e,hb,hc.trans he,he',?_⟩
  filter_upwards [h,hx,hv.eventually (eventually_ge_atTop 1),hv.eventually (scale_loss (13*(8+C)) hc),
    hv.eventually (scale_loss 10 hc'),hv.eventually (scale_loss 17 he),
    (Real.tendsto_log_atTop.comp hκ).eventually (eventually_ge_atTop 1)] with a h hx hu hb' hd he' hk' m hm hm'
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
  obtain ⟨q,z,hq,hn,hs,hz,hz'⟩ := exists_rounded_at_depth hm'' (zero_le_one.trans hB) hm hL ht h.2
  exact ⟨q,z,hq,hn,hs.trans he',hz,by simpa only [fineDepth,fineRadius,neg_mul] using hz'⟩

end
end ZilberPink.Precision.LineApprox
