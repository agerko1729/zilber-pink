import ZilberPink.PlaneComparisonSpectrum

/-! Analytic matrix series under multiplication and the Euler derivative. -/

namespace ZilberPink.Fuchsian.RegularSingular

open Set Filter Function Matrix Coordinates LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open FormalMultilinearSeries
variable {f g : ℂ → Mat r} {p q : FormalMultilinearSeries ℂ ℂ (Mat r)}

def series (A : ℕ → Mat r) : FormalMultilinearSeries ℂ ℂ (Mat r) :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (A n)

@[simp] theorem series_coeff (A : ℕ → Mat r) (n : ℕ) : (series A).coeff n = A n := by
  change (∏ _ : Fin n, (1:ℂ)) • A n = _
  simp

private theorem absolute (h : HasFPowerSeriesAt f p 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n => z^n • p.coeff n) (f z) ∧ Summable (fun n => ‖z^n • p.coeff n‖) := by
  filter_upwards [(hasFPowerSeriesAt_iff.mp h),Metric.eball_mem_nhds 0 h.radius_pos] with z hz hr
  exact ⟨by simpa using hz,by simpa only [apply_eq_pow_smul_coeff] using p.summable_norm_apply hr⟩

theorem product_sum (hf : HasFPowerSeriesAt f p 0) (hg : HasFPowerSeriesAt g q 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum
      (fun n => z^n • (∑ i ∈ Finset.range (n+1), p.coeff i * q.coeff (n-i))) (f z * g z) := by
  filter_upwards [absolute hf,absolute hg] with z hp hq
  rw [←hp.1.tsum_eq,←hq.1.tsum_eq]
  have h := hasSum_sum_range_mul_of_summable_norm' hp.2 hp.1.summable hq.2 hq.1.summable
  refine h.congr_fun fun n => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add,Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hi)]

theorem euler_sum (h : HasFPowerSeriesAt f p 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => z^n • ((n:ℂ) • p.coeff n)) (z • deriv f z) := by
  obtain ⟨R,hR⟩ := h
  filter_upwards [hasFPowerSeriesAt_iff.mp hR.fderiv.hasFPowerSeriesAt] with z hz
  rw [zero_add] at hz
  have hd := ((ContinuousLinearMap.apply ℂ (Mat r) 1).hasSum hz).const_smul z
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_smul,smul_zero,sub_zero]
  change HasSum _ (z • fderiv ℂ f z 1)
  refine hd.congr_fun fun n => ?_
  change z^(n+1) • ((↑(n+1):ℂ) • p.coeff (n+1)) = z • (z^n • p.derivSeries.coeff n 1)
  rw [derivSeries_coeff_one,Nat.cast_smul_eq_nsmul,pow_succ',mul_smul]

end
end ZilberPink.Fuchsian.RegularSingular
