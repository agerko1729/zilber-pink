import ZilberPink.ACQLength

/-! # Comparison of Hodge metrics on the complexification -/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix WeightEstimate

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r}

theorem sq_star (hB : Polarized w a Q B) (v : Vec r) : sq w a Q B (star v) = sq w a Q B v := by
  have he : star (dual w a B v) = dual w a B (star v) := by
    let T := torusOperator w a B Complex.I
    have hu : star (T.mulVec v) = (T.map (starRingEnd ℂ)).mulVec (star v) :=
      funext fun i => (starRingEnd ℂ).map_mulVec T v i
    exact hu.trans (congrArg (fun A : Mat r => A.mulVec (star v)) (torusOperator_conj hB _))
  have hp (x y : Vec r) : star (pairing Q x y) = pairing Q (star x) (star y) := by
    simp only [pairing,star_sum,star_mul',star_ratCast,Pi.star_apply]
  rw [sq_eq,sq_eq,← he,← hp]
  rfl

private theorem split (hB : Polarized w a Q B) (v : Vec r) :
    sq w a Q B (v+star v) + sq w a Q B (Complex.I • (v-star v)) = 4 * sq w a Q B v := by
  rw [sq_smul,Complex.norm_I,one_pow,one_mul]
  have he : sq w a Q B (v+star v) + sq w a Q B (v-star v) = 2 * (sq w a Q B v + sq w a Q B (star v)) := by
    unfold sq MetricCompact.quadratic
    simp only [star_add,star_sub,mulVec_add,mulVec_sub,dotProduct_add,add_dotProduct,sub_dotProduct,
      dotProduct_sub,Complex.add_re,Complex.sub_re]
    ring
  rw [he,sq_star hB]
  ring

theorem comparison_complex (hB : Polarized w a Q B) (hC : Polarized w a Q C)
    {L : ℝ} (h : ∀ v : Vec r, star v = v → sq w a Q C v ≤ L * sq w a Q B v) (v : Vec r) :
    sq w a Q C v ≤ L * sq w a Q B v := by
  have hr := h (v+star v) (by rw [star_add,star_star,add_comm])
  have hi := h (Complex.I • (v-star v)) (by
    rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
  have hh := add_le_add hr hi
  rw [← mul_add,split hC,split hB,mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

end ZilberPink.Coordinates.DiskMetric
