import ZilberPink.ABQVolume

/-!
# Bounding lattice minors by a lower volume estimate
-/

namespace ZilberPink.DyadicOrbit

open Module InnerProductSpace
noncomputable section

variable {q : ℕ} {V E : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (o : OrthonormalBasis (Fin q) ℂ E) (b : Basis (Fin q) ℂ V) (e : V ≃ₗ[ℂ] E)

theorem minor_bound_of_log_volume {k D : ℝ} (hk : 1 < k)
    (hV : -(3*D*q) ≤ Real.log ‖o.toBasis.det (b.map e)‖ / Real.log k)
    (v : Fin q → V) (hv : ∀ i, ‖e (v i)‖ ≤ k^D) : ‖b.det v‖ ≤ k^(4*D*q) := by
  have hk' := zero_lt_one.trans hk
  by_cases hn : b.det v = 0
  · rw [hn,norm_zero]; positivity
  obtain ⟨hi,hs⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hn)
  let a := (Basis.mk hi hs.ge).map e
  have he (i) : a i = e (v i) := by simp [a]
  have hd : (b.map e).det a = b.det v := by
    rw [Basis.det_map]
    apply congrArg b.det
    exact funext fun i => by simp [he]
  have ht := volume_bound o a (M := k^D) (fun i => (congrArg norm (he i)).le.trans (hv i))
  rw [← Basis.det_mul_det o.toBasis (b.map e) a,hd,norm_mul] at ht
  have hb := norm_pos_iff.mpr (o.toBasis.isUnit_det (b.map e)).ne_zero
  have ha := norm_pos_iff.mpr hn
  have hl := Real.log_le_log (mul_pos hb ha) ht
  rw [Real.log_mul hb.ne' ha.ne',Real.log_pow,Real.log_rpow hk'] at hl
  have h := (le_div_iff₀ (Real.log_pos hk)).mp hV
  apply (Real.log_le_log_iff ha (Real.rpow_pos_of_pos hk' _)).mp
  rw [Real.log_rpow hk']
  linarith only [h,hl]

end
end ZilberPink.DyadicOrbit
