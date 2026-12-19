import ZilberPink.StringGrowthStrip
import ZilberPink.ACQInvariant

/-! # Uniform propagation up the strip on invariant vectors

This version of `Shift.invariant_bound` propagates a prescribed
bound at a single height on a full horizontal period.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter Matrix FixedPart PuncturedLine DiskMetric
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {A : Mat r}

theorem Shift.invariant_transfer (h : Shift w a Q H A) {v : Vec r} (hv : star v = v)
    (he : A.mulVec v = v) {s B : ℝ} (hs : 1 < s)
    (hb : ∀ z : ℂ, z.im = s → |z.re| ≤ 1 → sq w a Q (H z) v ≤ B)
    {z : ℂ} (hz : s ≤ z.im) : sq w a Q (H z) v ≤ B := by
  have hs' := zero_lt_one.trans hs
  have hz' := hs'.trans_le hz
  by_cases hn : v = 0
  · simpa [hn,DiskMetric.sq,MetricCompact.quadratic] using hb ((s:ℂ)*Complex.I) (by simp) (by simp)
  obtain ⟨J⟩ := exists_layers w a
  obtain ⟨e,hp,hD⟩ := J.exists_good_pencil
  let u := fun z => (J.pencil e hp).potential Q (H z) v
  have hu (z : ℂ) (hz : 0 < z.im) : u z = -((sq w a Q (H z) v)^(-e)) := by
    change -((J.pencil e hp).total Q (H z) v ^ (-e)) = _
    rw [J.total_weil hp (h.horizontal _ hz).1 hv]
    rfl
  have hu' (z : ℂ) (hz : 0 < z.im) : u (z+1) = u z := by
    have ht := h.transport hz v
    rw [he] at ht
    rw [hu _ (by simpa using hz),hu _ hz,ht]
  have hb' : ∀ z : ℂ, z.im = s → |z.re| ≤ 1 → u z ≤ -B^(-e) := by
    intro t ht ht'
    have ht'' := ht.symm ▸ hs'
    rw [hu _ ht'',neg_le_neg_iff]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos (h.horizontal t ht'').1 hn)
      (hb t ht ht') (neg_nonpos.mpr hp.le)
  have ha : u z ≤ -B^(-e) := by
    refine Growth.periodic hu' ?_ hs hb' hz
    intro g x hg hx
    have ht : ∀ᶠ t in 𝓝 x, HorizontalAt w a Q (H ∘ g) t := by
      filter_upwards [hg.eventually_analyticAt,
        (Complex.continuous_im.continuousAt.comp hg.continuousAt).eventually (lt_mem_nhds hx)] with t ht hz
      exact HodgeMinors.horizontal_comp (h.horizontal _ hz) ht
    exact disk_potential ht hD hv hn
  rw [hu _ hz',neg_le_neg_iff] at ha
  have hB : 0 < B := (sq_pos (h.horizontal ((s:ℂ)*Complex.I) (by simpa using hs')).1 hn).trans_le
    (hb _ (by simp) (by simp))
  by_contra! hg
  exact (Real.rpow_lt_rpow_of_neg hB hg (neg_neg_of_pos hp)).not_ge ha

end ZilberPink.Coordinates.WeightEstimate
