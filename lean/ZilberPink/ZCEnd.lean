import ZilberPink.ZCModel

/-!
# A polynomial matrix model at a quasi-unipotent puncture
-/

namespace ZilberPink.Energy.Hermitian.Peripheral

open Matrix Set
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {r : ℕ} {A : Mat r} (P : Peripheral A)

noncomputable def model (s v : ℝ) : Mat r :=
  ∑ k ∈ Finset.range P.n, s ^ (2 * k) • pull (P.N ^ k) (P.angular v)

theorem model_smooth : ContDiff ℝ 1 (fun x : ℝ × ℝ => P.model x.1 x.2) := by
  unfold model angular
  fun_prop

theorem model_one (s : ℝ) : P.model s 1 = pull A (P.model s 0) := by
  rw [model, model, map_sum, angular_one, angular_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, pull_mul, pull_mul, (P.commutes.pow_left k).eq]

theorem pos_model {s v : ℝ} (hs : 0 < s) (hv : v ∈ Icc 0 1) : (P.model s v).PosDef := by
  unfold model
  have ha := P.pos_angular hv
  let f := fun k : ℕ => s ^ (2 * k) • pull (P.N ^ k) (P.angular v)
  have he : f 0 = P.angular v := by simp [f, pull_apply]
  have nn (k : ℕ) : (f k).PosSemidef :=
    (ha.posSemidef.conjTranspose_mul_mul_same (P.N ^ k)).smul (pow_nonneg hs.le _)
  change (∑ k ∈ Finset.range P.n, f k).PosDef
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero P.length.ne'
  rw [hm, Finset.sum_range_succ', he]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_sum _ (fun k _ => nn (k + 1))) ha

noncomputable def B (s : ℝ) (k : ℕ) := s ^ k • P.N ^ k

theorem B_last (s : ℝ) : P.B s P.n = 0 := by rw [B, N, P.nil, smul_zero]

theorem B_next (s : ℝ) (k : ℕ) : P.B s (k + 1) = s • (P.N * P.B s k) := by
  simp only [B, pow_succ', mul_smul_comm, smul_smul]

theorem pull_B (s : ℝ) (k : ℕ) (T : Mat r) :
    pull (P.B s k) T = s ^ (2 * k) • pull (P.N ^ k) T := by
  simp only [B, pull_apply, conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    two_mul, pow_add]

theorem model_eq (s v : ℝ) : P.model s v = ∑ k ∈ Finset.range P.n, pull (P.B s k) (P.angular v) := by
  simp only [model, pull_B]

end ZilberPink.Energy.Hermitian.Peripheral
