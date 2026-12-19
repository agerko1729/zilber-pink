import ZilberPink.TensorLogPolynomial

/-!
# Undoing a common integral multiple of tensor logarithms
-/

namespace ZilberPink.Coordinates.JointCusp

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix NormedSpace HodgeMinors
open scoped Matrix.Norms.Elementwise
variable {k d r p q : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H : Vec k × Vec d → Mat r}

open Twist

theorem tensor_phase_div {A : Mat r} {B : Mat (size r p q w)} {n : ℕ}
    (hA : IsNilpotent A) (hB : IsNilpotent B) (hn : 0 < n) (he : rep p q w (exp A) ^ n = exp B) (z : ℂ) :
    rep p q w (phase A z) = phase ((n:ℂ)⁻¹ • B) z := by
  have he' : rep p q w (exp ((n:ℂ) • A)) = exp B := by
    rw [Nat.cast_smul_eq_nsmul ℂ,Matrix.exp_nsmul,tensor_pow,he]
  have ha := tensor_phase (hA.smul (n:ℂ)) hB he' (z * (n:ℂ)⁻¹)
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  simpa only [phase,smul_smul,mul_assoc,inv_mul_cancel₀ hn',mul_one] using ha

theorem Logs.divide (h : Logs N) (n : ℕ) : Logs (fun i => (n:ℂ)⁻¹ • N i) := by
  refine ⟨fun i => (h.nilp i).smul _,?_,fun i j => ((h.commute i j).smul_left _).smul_right _⟩
  intro i σ
  ext u v
  change σ ((n:ℂ)⁻¹ * N i u v) = _
  have he : σ (N i u v) = N i u v := congrFun (congrFun (h.rational i σ) u) v
  rw [map_mul,map_inv₀,map_natCast,he]
  rfl

end
end ZilberPink.Coordinates.JointCusp
