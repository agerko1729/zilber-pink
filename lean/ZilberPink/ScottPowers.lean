import ZilberPink.ScottMatrices
import Mathlib.Algebra.Polynomial.Div

/-!
# A common polynomial for powers and conjugates of quasi-unipotent matrices
-/

namespace ZilberPink.Scott

open Polynomial
noncomputable section

variable {K G : Type} [Field K] [Group G] {r m : ℕ}

theorem powers {A : Mat K r} (h : (A^m-1)^r = 0) (k : ℕ) :
    ((A^k)^m-1)^r = 0 := by
  have hd : (X-1 : Polynomial K) ∣ X^k-1 := by
    rw [← C_1,dvd_iff_isRoot]
    simp [IsRoot]
  obtain ⟨q,hq⟩ := hd
  have he := congrArg (fun p : Polynomial K => aeval (A^m) (p^r)) hq
  dsimp only at he
  rw [mul_pow] at he
  simp only [map_mul,map_pow,map_sub,aeval_X,map_one,h,zero_mul] at he
  rwa [← pow_mul,mul_comm k m,pow_mul]

theorem conjugation (ρ : G →* Mat K r) (u v : G) (h : (ρ u ^ m-1)^r = 0) :
    (ρ (v*u*v⁻¹) ^ m-1)^r = 0 := by
  have hc : SemiconjBy (ρ v) (ρ u) (ρ (v*u*v⁻¹)) := by
    change ρ v * ρ u = ρ (v*u*v⁻¹) * ρ v
    rw [← map_mul,← map_mul,inv_mul_cancel_right]
  have hd : SemiconjBy (ρ v) (ρ u ^ m-1) (ρ (v*u*v⁻¹) ^ m-1) := by
    change ρ v * (ρ u ^ m-1) = (ρ (v*u*v⁻¹) ^ m-1) * ρ v
    rw [mul_sub,sub_mul,(hc.pow_right m).eq,mul_one,one_mul]
  apply ((Group.isUnit v).map ρ).mul_right_cancel
  rw [← (hd.pow_right r).eq,h,mul_zero,zero_mul]

end
end ZilberPink.Scott
