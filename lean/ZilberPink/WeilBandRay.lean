import ZilberPink.WeilBandOrbit
import ZilberPink.WeilBandPerturb
import ZilberPink.WeilBandSplits
import ZilberPink.WeilBandTilt

/-!
# Off-diagonal estimates for the Weil operator on a nilpotent ray

The grading differs from the vertical multiple of the monodromy
logarithm by a convergent family. The estimates are taken at the
heights used to test degrees of polynomials.
-/

namespace ZilberPink.Coordinates.WeilBand

open Matrix WeightEstimate HodgeMinors SplitLimit Filter
open scoped Topology

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {L N : Mat r} {D : Chains N}
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

theorem leading_twice {j : ℤ} {v : Vec r} (h : v ∈ D.level j) :
    Tendsto (fun n => (height n:ℂ)^(-j) • ((D.change hr n).l*(D.change hr n).l).mulVec v)
      atTop (𝓝 ((D.project j).mulVec v)) := by
  apply D.tendsto_coord
  intro s
  have he (n) : D.B.coord s ((height n:ℂ)^(-j) • ((D.change hr n).l*(D.change hr n).l).mulVec v) =
      (radius n:ℂ)^(D.grade s-j+(D.grade s-j)) * D.B.coord s v := by
    simp only [map_smul,← mulVec_mulVec,Chains.change,Chains.dilation,D.graded_coord,smul_eq_mul,
      height,pow_two,Complex.ofReal_mul,mul_zpow,zpow_add₀ (radius_ne n),sub_eq_add_neg]
    ring
  simp only [he,D.project_coord]
  rcases lt_trichotomy (D.grade s) j with he|he|he
  · rw [if_neg he.ne]
    simpa only [zero_mul] using (negative_power (by omega : D.grade s-j+(D.grade s-j) < 0)).mul_const (D.B.coord s v)
  · simp [he]
  simp [(D.mem_level ..).mp h s he,he.ne']

structure Ray (D : Chains N) (w : ℤ) (a : Fin r → ℤ) (L : Mat r) where
  B : Family r
  split : ∀ᶠ n in atTop, Splits w a (phase N (vertical n)*L) (B n)
  grading : Limit (fun n => grade w a (B n)-vertical n • N)
  scaled : ∀ j, ∀ v ∈ D.level j, Limit (fun n => (height n:ℂ)^(-j) • (weil w a (B n)).mulVec v)

include hr in
theorem exists_ray (hn : IsNilpotent N) (h : D.LimitFiltration w a L) : Nonempty (Ray D w a L) := by
  obtain ⟨Q,B,hB,hb⟩ := h.split
  have hm := h.comparison_commute (hr (starRingAut (R := ℂ)))
  have ht := comparison_tendsto hr h
  obtain ⟨U,hu,ht',hh⟩ := (graded D hr hB).perturb hB.pol.basis (hr (starRingAut (R := ℂ))) (band_tilt hr _ hm) ht
  obtain ⟨V,hv,he⟩ := hu.inverse ht'
  refine ⟨⟨orbit (D.change hr) U B,?_,grade_limit D hr hB hu hv he,?_⟩⟩
  · have hd : ∀ᶠ X : Mat r in 𝓝 1, X.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne (by simp)
    filter_upwards [ht.eventually hd,ht'.eventually hd,hh] with n hl hu hh
    refine hh.splits hB.pol ?_ hl hu (D.change hr n) fun p => comparison_maps hr h hn hb p n
    rw [det_mul]
    exact mul_ne_zero (phase_det _ _) h.det
  obtain ⟨Z,⟨A,hA⟩,hf⟩ := weil_deformation D hr hB hu hv he
  intro j v hv
  refine ⟨_,(tendsto_action hA (leading_twice hr hv)).congr' (hf.mono fun n he => ?_)⟩
  dsimp only
  rw [he,mulVec_smul,mulVec_mulVec]

end
end ZilberPink.Coordinates.WeilBand
