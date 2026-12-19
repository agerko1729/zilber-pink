import ZilberPink.ADATest

/-! # Flat vectors in the kernel of a nilpotent logarithm -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace HodgeMinors Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {N : Mat r} {v : Vec r}

theorem kernel_fixed (hn : IsNilpotent N) (hv : N.mulVec v = 0) (z : ℂ) :
    (phase N z).mulVec v = v := by
  obtain ⟨m,hm⟩ := hn
  have hp : phase N z = ∑ j ∈ Finset.range (m+1), (j.factorial:ℂ)⁻¹ • (z • N)^j := by
    rw [phase,exp_eq_tsum ℂ]
    apply tsum_eq_sum
    intro j hj
    rw [smul_pow,pow_eq_zero_of_le (by simp only [Finset.mem_range] at hj; omega : m ≤ j) hm,smul_zero,smul_zero]
  rw [hp,sum_mulVec,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  intro j _ hj
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [smul_mulVec,pow_succ,← mulVec_mulVec,smul_mulVec,hv,smul_zero,mulVec_zero,smul_zero]

theorem kernel_step (hn : IsNilpotent N) (hv : N.mulVec v = 0) (a : Fin r → ℤ) (B : Mat r) (p : ℤ) (z : ℂ) :
    v ∈ step a (phase N z * B) p ↔ v ∈ step a B p := by
  rw [step,columnSpace_mul]
  constructor
  · rintro ⟨u,hu,he⟩
    have eq := congrArg (phase N (-z)).mulVec he
    rw [mulVec_mulVec,phase_neg_mul,one_mulVec,kernel_fixed hn hv] at eq
    exact eq ▸ hu
  exact fun h => ⟨v,h,kernel_fixed hn hv z⟩

theorem step_dichotomy {A : ℂ → Mat r} (ha : AnalyticAt ℂ A 0) (hd : (A 0).det ≠ 0)
    (a : Fin r → ℤ) (p : ℤ) (v : Vec r) :
    (∀ᶠ t in 𝓝 (0:ℂ), v ∈ step a (A t) p) ∨ (∀ᶠ t in 𝓝[≠] (0:ℂ), v ∉ step a (A t) p) := by
  let L := ContinuousLinearMap.apply ℂ (Vec r) v
  have h : AnalyticAt ℂ (fun t => test a p (A t) v) 0 := (L.analyticAt _).comp (analytic_test a p ha hd)
  have he : ∀ᶠ t in 𝓝 0, (A t).det ≠ 0 := ha.continuousAt.eventually
    (continuous_id.matrix_det.continuousAt.eventually_ne hd)
  rcases h.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact Or.inl ((he.and h).mono fun _ ht => (test_zero _ _ ht.1 v).mp ht.2)
  exact Or.inr (((he.filter_mono nhdsWithin_le_nhds).and h).mono fun _ ht h => ht.2 ((test_zero _ _ ht.1 v).mpr h))

end ZilberPink.Coordinates.WeightEstimate
