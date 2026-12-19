import ZilberPink.ABMProduct
import ZilberPink.ZMBound

/-!
# A uniform polynomial bound with compact parameters

On the compact set of comparison points the continuous
negative potential is bounded away from zero. Inverting
the potential gives a bound of integral degree.
-/

namespace ZilberPink.Coordinates.HalfplaneProduct

open Set FixedPart PuncturedLine
noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {k : ℕ}

theorem family_bound {u : K → Vec k → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (univ ×ˢ anchors k))
    (hn : ∀ p z, z ∈ upper k → u p z < 0)
    (h : ∀ p z, z ∈ upper k → ∀ i t, 0 < t.im → ContinuousAt (u p ∘ Function.update z i) t ∧
      MaximumGerm (u p ∘ Function.update z i) t) :
    ∃ c : ℝ, 0 < c ∧ ∀ p z, (∀ i, 1 ≤ (z i).im) → c ≤ -u p z * (8 * (1+‖z‖)^2)^k := by
  have hpos (q : K × Vec k) (hq : q ∈ univ ×ˢ anchors k) :
      0 < -(Function.uncurry u q) := neg_pos.mpr (hn _ _ (anchors_upper hq.2))
  obtain ⟨c,hc',hl⟩ := (isCompact_univ.prod compact_anchors).exists_forall_le' hc.neg hpos
  refine ⟨c,hc',fun p z hz => ?_⟩
  obtain ⟨w,hw,hh⟩ := product_bound (hn p) (h p) z hz
  exact (hl (p,w) ⟨mem_univ _,hw⟩).trans hh

theorem power_bound {e c : ℝ} (he : 0 < e) (hc : 0 < c) (d : ℕ) :
    ∃ C N : ℕ, ∀ (x u : ℝ), 1 ≤ x → 0 < u →
      c ≤ -boundedPower e u * (8*x^2)^d → u ≤ (C : ℝ)*x^N := by
  let A := (8:ℝ)^d / c
  have ha : 0 < A := div_pos (pow_pos (by norm_num) _) hc
  obtain ⟨C,hC⟩ := exists_nat_ge (A^e⁻¹)
  obtain ⟨N,hN⟩ := exists_nat_ge (((2*d:ℕ):ℝ) * e⁻¹)
  refine ⟨C,N,fun x u hx hu h => ?_⟩
  have h₀ : 0 ≤ x := zero_le_one.trans hx
  have hp := Real.rpow_pos_of_pos hu e
  have hh : u^e ≤ A * x^(2*d) := by
    rw [boundedPower,neg_neg,Real.rpow_neg hu.le,inv_mul_eq_div,mul_pow,← pow_mul] at h
    rw [show A = 8^d/c from rfl,div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
    exact (le_div_iff₀ hp).mp h
  calc
    u = (u^e)^e⁻¹ := by rw [← Real.rpow_mul hu.le,mul_inv_cancel₀ he.ne',Real.rpow_one]
    _ ≤ (A*x^(2*d))^e⁻¹ := Real.rpow_le_rpow hp.le hh (inv_nonneg.mpr he.le)
    _ = A^e⁻¹ * x^(((2*d:ℕ):ℝ)*e⁻¹) := by
      rw [Real.mul_rpow ha.le (pow_nonneg h₀ _),Real.rpow_mul h₀,Real.rpow_natCast]
    _ ≤ (C:ℝ)*x^N := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hx hN)
        (Real.rpow_nonneg h₀ _) (Nat.cast_nonneg _)

end
end ZilberPink.Coordinates.HalfplaneProduct
