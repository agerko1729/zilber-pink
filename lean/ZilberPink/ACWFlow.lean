import ZilberPink.ACWSharp
import ZilberPink.ACHBranch

/-!
# A conjugation formula with only two nonzero brackets
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

open HodgeMinors NormedSpace
open scoped Matrix.Norms.Frobenius

theorem phase_comm {T U V : Mat r} (h₁ : comm T N = U) (h₂ : comm U N = (2:ℂ) • V)
    (h₃ : comm V N = 0) (z : ℂ) :
    T * phase N z = phase N z * (T + z • U + z^2 • V) := by
  let P := fun t : ℂ => T + t • U + t^2 • V
  have he (t : ℂ) : comm (P t) N = U + (2*t) • V := by
    calc
      _ = comm T N + t • comm U N + t^2 • comm V N := by
        simp only [P,comm,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
        abel
      _ = _ := by rw [h₁,h₂,h₃,smul_zero,add_zero,smul_smul,mul_comm]
  have hp (t : ℂ) : HasDerivAt P (comm (P t) N) t := by
    rw [he t]
    have h := (((hasDerivAt_id t).smul_const U).const_add T).add (((hasDerivAt_id t).pow 2).smul_const V)
    simpa [P,Pi.add_def] using h
  let f := fun t : ℂ => exp (t • N) * P t * exp (t • (-N))
  have hd (t : ℂ) : HasDerivAt f 0 t := by
    have h := ((hasDerivAt_exp_smul_const N t).fun_mul (hp t)).fun_mul (hasDerivAt_exp_smul_const' (-N) t)
    have hh : (exp (t • N)*N*P t + exp (t • N)*comm (P t) N)*exp (t • (-N)) +
        exp (t • N)*P t*((-N)*exp (t • (-N))) = 0 := by
      unfold comm
      noncomm_ring
    rw [← hh]
    exact h
  have hh := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) z 0
  have hf : f z = phase N z * P z * phase N (-z) := by simp [f,phase]
  rw [hf,show f 0 = T by simp [f,P]] at hh
  change T * phase N z = phase N z * P z
  rw [← hh,mul_assoc,phase_neg_mul,mul_one]

end
end ZilberPink.Coordinates.SplitLimit
