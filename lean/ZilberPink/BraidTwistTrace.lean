import ZilberPink.BraidTwistAction
import ZilberPink.YPMonodromy

/-! An explicit infinite sequence of integral traces in a single cyclic orbit. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

def ρ : Γ →* Mat 2 := system.loopMatrices (classicalLine sites) base

theorem rho_around : ρ around = -down h := travel_circle false
theorem rho_small : ρ small = up h := travel_circle true
theorem rho_reflected : ρ reflected = up h := travel_outer

theorem down_add (s t : ℂ) : down (s+t) = down s * down t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [down,Matrix.mul_apply,Fin.sum_univ_two]

@[simp] theorem down_zero : down 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [down]

theorem down_pow (t : ℂ) (k : ℕ) : down t ^ k = down (k*t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,←down_add,Nat.cast_succ,add_mul,one_mul]

theorem trace_shears (a b : ℂ) : (down b * up a * down (-b) * up a).trace = 2 - b^2*a^2 := by
  simp [down,up,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem trace_twist (k : ℕ) : (ρ ((α^(2*k)) (small * reflected))).trace = 2 - 64*(k:ℂ)^2 := by
  let b : ℂ := k*(h+h)
  have he : ρ (around^(2*k)) = down b := by
    rw [map_pow,rho_around,pow_mul,pow_two,neg_mul_neg,←down_add,down_pow]
  have hf : ρ (around^(2*k))⁻¹ = down (-b) := by
    have h₁ : ρ (around^(2*k))⁻¹ * down b = 1 := by rw [←he,←map_mul,inv_mul_cancel,map_one]
    calc
      _ = ρ (around^(2*k))⁻¹ * (down b * down (-b)) := by rw [←down_add,add_neg_cancel,down_zero,mul_one]
      _ = _ := by rw [←mul_assoc,h₁,one_mul]
  rw [iterates,map_mul,map_mul,map_mul,rho_small,rho_reflected,he,hf,trace_shears]
  have hh : b^2 = 16*(k:ℂ)^2 := by
    rw [show b = (2*k)*h by unfold b; ring,mul_pow,hsq]
    ring
  rw [hh,hsq]
  ring

theorem infinite_traces : (range fun k : ℕ => (ρ ((α^k) (small * reflected))).trace).Infinite := by
  have hi : Injective (fun k : ℕ => (ρ ((α^(2*k)) (small * reflected))).trace) := by
    intro i j he
    simp only [trace_twist] at he
    have h : (i:ℂ)^2 = (j:ℂ)^2 := by linear_combination -he/64
    have h' : i^2 = j^2 := by exact_mod_cast h
    nlinarith
  apply (infinite_range_of_injective hi).mono
  rintro _ ⟨k,rfl⟩
  exact mem_range_self (2*k)

end
end ZilberPink.BraidTwist
