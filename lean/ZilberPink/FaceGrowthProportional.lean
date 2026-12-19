import ZilberPink.FaceGrowthFunctor
import ZilberPink.FaceGrowthPencil

/-! # Nonzero face sums of positive multiples have common weights -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix WeightEstimate Set

variable {r k : ℕ} {N : Fin k → Mat r} {M : Mat r} {a : Fin k → ℝ}

theorem proportional_ray (ha : ∀ i, 0 < a i) (h : ∀ i, N i = (a i:ℂ) • M)
    (m : Fin k → ℕ) (hm : ∃ i, 0 < m i) :
    ∃ c : ℂ, c ≠ 0 ∧ generator N (index m) = c • M := by
  let b := ∑ i, (m i:ℝ)*a i
  have hb : 0 < b := by
    obtain ⟨i,hi⟩ := hm
    exact Finset.sum_pos' (fun i _ => mul_nonneg (Nat.cast_nonneg _) (ha i).le)
      ⟨i,Finset.mem_univ _,mul_pos (Nat.cast_pos.mpr hi) (ha i)⟩
  refine ⟨b,Complex.ofReal_ne_zero.mpr hb.ne',?_⟩
  simp only [generator,index,h,smul_smul,← Finset.sum_smul,b,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]

theorem Logs.commonWeights_of_proportional (hn : Logs N) (D : Chains (generator N (index 1)))
    (ha : ∀ i, 0 < a i) (h : ∀ i, N i = (a i:ℂ) • M) : CommonWeights N D := by
  intro I hi
  obtain ⟨i,hi⟩ := hi
  obtain ⟨b,hb,he⟩ := proportional_ray ha h (faceIndex I) ⟨i,by simp [faceIndex,hi]⟩
  obtain ⟨c,hc,hf⟩ := proportional_ray ha h 1 ⟨i,zero_lt_one⟩
  obtain ⟨E⟩ := exists_chains (hn.rational_ray (faceIndex I)) (nilpotent_generator hn.commute hn.nilp _)
  have he' : generator N (index (faceIndex I)) = (b/c) • generator N (index 1) := by
    rw [he,hf,smul_smul,div_mul_cancel₀ _ hc]
  exact ⟨E,E.level_eq_of_smul D (div_ne_zero hb hc) he'⟩

theorem killed_of_proportional (ha : ∀ i, 0 < a i) (h : ∀ i, N i = (a i:ℂ) • M)
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) {v : Vec r} (hv : (generator N (index m)).mulVec v = 0) (i : Fin k) :
    (N i).mulVec v = 0 := by
  obtain ⟨c,hc,hf⟩ := proportional_ray ha h m ⟨i,hm i⟩
  rw [hf,smul_mulVec] at hv
  rw [h,smul_mulVec,(smul_eq_zero.mp hv).resolve_left hc,smul_zero]

end ZilberPink.Coordinates.JointCusp
