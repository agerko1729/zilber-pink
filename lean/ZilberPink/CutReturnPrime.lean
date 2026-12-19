import ZilberPink.BandRegionFine

/-!
# The row dimension is intrinsic to the sequence of primes
-/

namespace ZilberPink.Precision.Locus

open Set Function Filter Metric Coordinates MvPolynomial PrimeChart Separation Module RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ}

namespace MaximalSystem
variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) (B : MaximalSystem L u y)

theorem dimension_of_prime (hu : Tendsto u (L : Filter ℕ) atTop) (h : N.prime =ᶠ[(L : Filter ℕ)] B.prime) :
    dimension N.s = dimension B.s := by
  have hdet : ∀ᶠ a in (L : Filter ℕ), (atPoint (N.p a) (y a)).det ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro hz
    have hh := (B.low_iff hu ((N.low_jac hu).det hu)).mpr (hz.mono fun a ha => by rw [RingHom.map_det]; exact ha)
    obtain ⟨a,he,hm⟩ := (h.and hh).exists
    rw [← he] at hm
    have hv := (N.chart a).center_mem _ hm
    rw [RingHom.map_det] at hv
    exact N.det a hv
  obtain ⟨a,he,hd,hz,hw⟩ := (h.and (hdet.and (N.system.zero.and B.system.zero))).exists
  obtain ⟨A⟩ := exists_chart N.s hd
  have hy : y a ∈ PrimeChart.locus (N.prime a) := he.symm ▸ (B.chart a).center_mem
  have hA := (N.chart a).prime_eq_at_regular A hz hy
  have ha := A.finrank_zariskiTangent (fun j hj => hy _ ((N.chart a).row_mem hz hj))
  rw [hA] at ha
  change finrank ℂ (zariskiTangent (N.prime a) (y a)) = _ at ha
  rw [he] at ha
  exact ha.symm.trans ((B.chart a).finrank_zariskiTangent hw)

end MaximalSystem
end
end ZilberPink.Precision.Locus
