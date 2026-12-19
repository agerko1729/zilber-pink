import ZilberPink.ACQSkew
import ZilberPink.ACBMetric

/-!
# Bounds for dual strings of the nilpotent logarithm
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace DiskMetric PuncturedLine

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {H : ℂ → Mat r} {N : Mat r}

private theorem represents (hq : Q.det ≠ 0) (f : Vec r →ₗ[ℂ] ℂ)
    (hf : ∀ i, star (f (Pi.single i 1)) = f (Pi.single i 1)) :
    ∃ v : Vec r, star v = v ∧ ∀ u, pairing Q u v = f u := by
  let v := ∑ i, f (Pi.single i 1) • dualVector Q i
  refine ⟨v,by simp only [v,star_sum,star_smul,hf,star_dualVector],fun u => ?_⟩
  have hu := congrArg f ((Pi.basisFun ℂ (Fin r)).sum_repr u)
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] at hu
  rw [← hu,pairing_eq_dotProduct,show v = _ from rfl,mulVec_sum,dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mulVec_smul,dotProduct_smul,← pairing_eq_dotProduct,pairing_dualVector hq,smul_eq_mul,mul_comm]

private theorem zero_of_orthogonal (hq : Q.det ≠ 0) {v : Vec r} (h : ∀ u, pairing Q u v = 0) :
    v = 0 := by
  have he : (Q.map (algebraMap ℚ ℂ)).mulVec v = 0 := by
    funext i
    simpa only [pairing_eq_dotProduct,single_one_dotProduct,Pi.zero_apply] using h (Pi.single i 1)
  have hi : IsUnit (Q.map (algebraMap ℚ ℂ)) :=
    ((isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hq)).map (algebraMap ℚ ℂ).mapMatrix
  exact mulVec_injective_of_isUnit hi (he.trans (mulVec_zero _).symm)

theorem Shift.dual_log_bound (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : N.map (starRingEnd ℂ) = N) (f : Vec r →ₗ[ℂ] ℂ)
    (hf : ∀ i, star (f (Pi.single i 1)) = f (Pi.single i 1)) {l j : ℕ}
    (hl : ∀ u, f ((N^(l+1)).mulVec u) = 0) (hj : j ≤ l) (K : ℝ) :
    ∃ b C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, b < z.im → |z.re| ≤ K → ∀ u,
      ‖f ((N^j).mulVec u)‖^2 ≤ sq w a Q (H z) u * (C * z.im ^ ((l:ℤ) - 2*j)) := by
  have hq := (h.horizontal Complex.I (by simp)).1.nondegenerate
  obtain ⟨v,hv,he⟩ := represents hq f hf
  have hl' : (N^(l+1)).mulVec v = 0 := by
    apply zero_of_orthogonal hq
    intro u
    have hp := h.adjoint_pow hn (l+1) u v
    rw [he,hl] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨b,C,hC,hb⟩ := h.log_bound hn hr hv hl' hj K
  refine ⟨max 0 b,C,hC,fun z hz hk u => ?_⟩
  have hB := (h.horizontal z ((le_max_left _ _).trans_lt hz)).1
  rw [← he,h.adjoint_pow hn,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have ht : star ((N^j).mulVec v) = (N^j).mulVec v := by rw [star_action (real_pow hr j),hv]
  exact (pairing_bound hB u ht).trans
    (mul_le_mul_of_nonneg_left (hb z ((le_max_right _ _).trans_lt hz) hk) (DiskMetric.sq_nonneg hB u))

end ZilberPink.Coordinates.WeightEstimate
