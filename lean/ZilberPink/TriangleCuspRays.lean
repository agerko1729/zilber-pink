import ZilberPink.TriangleCuspNormalize
import ZilberPink.CMSubstitution

/-!
# Simultaneous leading terms of three modular functions

Translate the first argument by an integer to remove the phase
from the second. Only the relative translation appears in the
leading coefficient of the third.
-/

namespace ZilberPink.Legendre.TriangleCusp

open CM Filter
open scoped Topology
noncomputable section

def q (z : ℂ) := Q 1 z ^ 2

def phase (b : ℚ) := Complex.exp (-(b : ℂ) * (2 * Real.pi * Complex.I))

theorem phase_ne (b : ℚ) : phase b ≠ 0 := Complex.exp_ne_zero _

theorem phase_int (b : ℤ) : phase b = 1 := by
  simpa [phase] using Complex.exp_int_mul_two_pi_mul_I (-b)

theorem q_limit : Tendsto q cusp (𝓝 0) := by simpa [q] using (Q_limit Nat.zero_lt_one).pow 2

def ray (d : ℕ) (b : ℚ) (z : ℂ) := (d : ℂ)*z + b

theorem ray_tendsto {d : ℕ} (hd : 0 < d) (b : ℚ) : Tendsto (ray d b) cusp cusp := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def,ray,Complex.mul_im] using
    im_cusp.const_mul_atTop (show 0 < (d : ℝ) by exact_mod_cast hd)

theorem ray_limit {d : ℕ} (hd : 0 < d) (b : ℚ) :
    Tendsto (fun z => q z ^ d * Andre.j (ray d b z)) cusp (𝓝 (phase b)) := by
  have he (z : ℂ) : phase b * q (ray d b z) = q z ^ d := by
    unfold phase q Q ray
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h : Tendsto (fun z => q z * Delta.J z) cusp (𝓝 1) := (Delta.generator Nat.zero_lt_one).leading.limit
  have hh : Tendsto (fun z => q z * Andre.j z) cusp (𝓝 1) := by
    simpa only [← mul_add,zero_mul,add_zero,Andre.j] using h.add (q_limit.mul_const 768)
  simpa only [Function.comp_apply,← mul_assoc,he,mul_one] using
    (hh.comp (ray_tendsto hd b)).const_mul (phase b)

variable (S T : Sheet)

def shift : ℚ := (T.a - S.a) / (T.n : ℚ)
def slope : ℚ := (S.n : ℚ) / T.n
def run := ray (S.n*T.n) (-S.a)

theorem arg_run (z : ℂ) : S.arg (run S T z) = ray T.n 0 z ∧ T.arg (run S T z) = ray S.n (shift S T) z := by
  have hS : (S.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.pos.ne'
  have hT : (T.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.pos.ne'
  unfold Sheet.arg run shift ray
  push_cast
  constructor <;> field_simp <;> ring

abbrev Index := Fin 3 →₀ ℕ

def weight (i : Index) := S.n*T.n*i 0 + T.n*i 1 + S.n*i 2

def term (i : Index) (z : ℂ) := ∏ j, triple S.arg T.arg (run S T z) j ^ i j

theorem term_limit (i : Index) :
    Tendsto (fun z => q z ^ weight S T i * term S T i z) cusp (𝓝 (phase (shift S T)^i 2)) := by
  have h₀ := (ray_limit (Nat.mul_pos S.pos T.pos) (-S.a)).pow (i 0)
  have h₁ := (ray_limit T.pos 0).pow (i 1)
  have h₂ := (ray_limit S.pos (shift S T)).pow (i 2)
  have hp : phase (-S.a) = 1 := by simpa only [Int.cast_neg] using phase_int (-S.a)
  have hh := (h₀.mul h₁).mul h₂
  rw [hp,show phase 0 = 1 by simp [phase],one_pow,one_pow,one_mul,one_mul] at hh
  refine hh.congr' (.of_forall fun z => ?_)
  dsimp only [term,weight]
  rw [Fin.prod_univ_three]
  change _ = _ * (Andre.j (run S T z)^i 0 * Andre.j (S.arg (run S T z))^i 1 *
    Andre.j (T.arg (run S T z))^i 2)
  rw [(arg_run S T z).1,(arg_run S T z).2,run]
  simp only [pow_add,pow_mul,mul_pow]
  ring

end
end ZilberPink.Legendre.TriangleCusp
