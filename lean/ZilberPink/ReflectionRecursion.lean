import ZilberPink.ReflectionMatrix

/-!
# Trace recurrences for a rank-one perturbation
-/

namespace ZilberPink.Reflection

open Scott
noncomputable section

variable {K : Type} [Field K] {r : ℕ}
    (A R : Mat K r) (j n : ℕ)

def mixed := (A^j * (A*(1+R))^n).trace

def marked := ((A*(1+R))^n * A^j * R).trace

theorem mixed_succ : mixed A R j (n+1) = mixed A R (j+1) n + marked A R (j+1) n := by
  unfold mixed marked
  let U := (A*(1+R))^n
  rw [pow_succ' (A*(1+R))]
  change (A^j * (A * (1+R) * U)).trace = _ + (U * A^(j+1) * R).trace
  rw [← mul_assoc,← mul_assoc,← pow_succ,mul_add,mul_one,add_mul,Matrix.trace_add,
    Matrix.trace_mul_comm (A^(j+1)*R),mul_assoc]

theorem marked_succ (h : Contracts R) :
    marked A R j (n+1) = marked A R (j+1) n + marked A R j 0 * marked A R 1 n := by
  unfold marked
  let U := (A*(1+R))^n
  rw [pow_succ (A*(1+R)),pow_zero,one_mul,pow_one]
  change ((U * (A * (1+R))) * A^j * R).trace =
    (U * A^(j+1) * R).trace + (A^j * R).trace * (U * A * R).trace
  have he : U * (A * (1+R)) * A^j * R = U * A^(j+1) * R + (U*A) * (R * A^j * R) := by
    rw [pow_succ',mul_add,mul_one,mul_add,add_mul,add_mul]
    simp only [mul_assoc]
  rw [he,h,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]

end
end ZilberPink.Reflection
