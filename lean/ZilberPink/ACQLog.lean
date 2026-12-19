import ZilberPink.ACQPairing
import ZilberPink.ACHNilpotent

/-!
# Passing from the monodromy difference to its logarithm
-/

namespace ZilberPink.Coordinates.WeightEstimate

open DiskMetric Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {B A N : Mat r}

theorem real_pow (hn : N.map (starRingEnd ℂ) = N) (k : ℕ) :
    (N^k).map (starRingEnd ℂ) = N^k := by
  change (starRingEnd ℂ).mapMatrix (N^k) = N^k
  rw [map_pow,show (starRingEnd ℂ).mapMatrix N = N from hn]

private theorem factor (h : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N) :
    ∃ P : Mat r, IsUnit P ∧ Commute N P ∧ P.map (starRingEnd ℂ) = P ∧ exp N - 1 = N * P := by
  obtain ⟨n,hn⟩ := h
  let B := ∑ i ∈ Finset.range n, ((2+i).factorial:ℂ)⁻¹ • N^i
  have he : exp N = 1 + N + N^2 * B := by
    have he' : exp N = ∑ i ∈ Finset.range (2+n), (i.factorial:ℂ)⁻¹ • N^i := by
      rw [exp_eq_tsum ℂ]
      apply tsum_eq_sum
      intro i hi
      have hh : n ≤ i := by simp only [Finset.mem_range,not_lt] at hi; omega
      rw [pow_eq_zero_of_le hh hn,smul_zero]
    rw [he',Finset.sum_range_add]
    congr 1
    · simp [Finset.sum_range_succ]
    unfold B
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,← pow_add]
  have hb : Commute N B := by
    change N * B = B * N
    unfold B
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,smul_mul_assoc,← pow_succ',← pow_succ]
  have hc : (starRingEnd ℂ).mapMatrix B = B := by
    unfold B
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j k
    change (starRingEnd ℂ) (((2+i).factorial:ℂ)⁻¹ * (N^i) j k) = _
    rw [map_mul,map_inv₀,map_natCast,show (starRingEnd ℂ) ((N^i) j k) = (N^i) j k from
      congrArg (fun T : Mat r => T j k) (real_pow hr i)]
    rfl
  have hu : IsNilpotent (N * B) := ⟨n,by rw [hb.mul_pow,hn,zero_mul]⟩
  refine ⟨1+N*B,hu.isUnit_one_add,(Commute.one_right _).add_right ((Commute.refl N).mul_right hb),?_,?_⟩
  · change (starRingEnd ℂ).mapMatrix (1+N*B) = _
    rw [map_add,map_one,map_mul,show (starRingEnd ℂ).mapMatrix N = N from hr,hc]
  rw [he]
  noncomm_ring

private theorem diff_represents (hn : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N) {v : Vec r}
    (hv : star v = v) {l j : ℕ} (hl : (N^(l+1)).mulVec v = 0) :
    ∃ u : Vec r, star u = u ∧ diff (exp N) (l+1) u = 0 ∧ diff (exp N) j u = (N^j).mulVec v := by
  obtain ⟨P,hP,hc,hR,he⟩ := factor hn hr
  let u := (P^j)⁻¹.mulVec v
  have hu : (P^j).mulVec u = v := by
    unfold u
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hP.pow j)),one_mulVec]
  have hi := mulVec_injective_of_isUnit (hP.pow j)
  have hv' : (N^(l+1)).mulVec u = 0 := by
    apply hi
    rw [mulVec_mulVec,← (hc.pow_pow _ _).eq,← mulVec_mulVec,hu,hl,mulVec_zero]
  refine ⟨u,hi ?_,?_,?_⟩
  · rw [← star_action (real_pow hR j),hu,hv]
  · rw [diff,he,hc.eq,hc.symm.mul_pow,← mulVec_mulVec,hv',mulVec_zero]
  rw [diff,he,hc.mul_pow,← mulVec_mulVec,hu]

theorem Shift.log_bound (h : Shift w a Q H (exp N)) (hn : IsNilpotent N) (hr : N.map (starRingEnd ℂ) = N)
    {v : Vec r} (hv : star v = v) {l j : ℕ} (hl : (N^(l+1)).mulVec v = 0) (hj : j ≤ l) (K : ℝ) :
    ∃ b C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, b < z.im → |z.re| ≤ K →
      sq w a Q (H z) ((N^j).mulVec v) ≤ C * z.im ^ ((l:ℤ) - 2*j) := by
  obtain ⟨u,hu,hl',he⟩ := diff_represents (j := j) hn hr hv hl
  simpa only [he] using h.string_bound hu hl' hj K

end ZilberPink.Coordinates.WeightEstimate
