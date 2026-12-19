import ZilberPink.OJColumn
import Mathlib.Tactic.FieldSimp

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

variable {f g : ℂ → ℂ}

def scaled (D : ℂ) (f : ℂ → ℂ) (n : ℕ) := D^n * coeff f n

@[simp] theorem scaled_zero (D : ℂ) (f : ℂ → ℂ) : scaled D f 0 = f 0 := by
  simp [scaled,coeff]

theorem scaled_const (D a : ℂ) (k : ℕ) :
    scaled D (fun _ => a) k = if k = 0 then a else 0 := by
  by_cases h : k = 0 <;> simp [scaled,coeff,h,iteratedDeriv_const]

theorem scaled_const_mul (D a : ℂ) (f : ℂ → ℂ) (k : ℕ) :
    scaled D (fun z => a * f z) k = a * scaled D f k := by
  unfold scaled coeff
  rw [iteratedDeriv_const_mul_field]
  ring

theorem scaled_add (D : ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    scaled D (fun z => f z + g z) k = scaled D f k + scaled D g k := by
  unfold scaled coeff
  rw [iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div,mul_add]

/-- Scaling the Taylor coefficients commutes with convolution. -/
theorem scaled_mul (D : ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    scaled D (fun z => f z * g z) k =
      ∑ i ∈ Finset.range (k+1), scaled D f i * scaled D g (k-i) := by
  unfold scaled coeff
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : (k.choose i : ℂ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
  have hd : D^k = D^i * D^(k-i) := by rw [← pow_add,Nat.add_sub_of_le him]
  have hn (j : ℕ) : (j.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hn]
  rw [← he,hd]
  ring

theorem scaled_congr (D : ℂ) (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    scaled D f n = scaled D g n := by
  unfold scaled coeff
  rw [h.iteratedDeriv_eq n]

end
end ZilberPink.FrameTaylor
