import ZilberPink.Energy.Lifting
import ZilberPink.YDEnergyCutoff

/-!
# An explicit cutoff for short loops

Here n is the number of base punctures, d bounds the
comparison degree, t bounds the logarithmic base size,
M bounds the logarithmic gradient relative to the cusp
density, and E is the energy at the marked lift.
-/

namespace ZilberPink.PathCover

open Energy

noncomputable section

def energyLip : ℝ := Cutoff.bounded_deriv_energy.choose

theorem energyLip_nonneg : 0 ≤ energyLip := Cutoff.bounded_deriv_energy.choose_spec.1

theorem energyLip_bound (T x : ℝ) : |deriv (Cutoff.energy T) x| ≤ energyLip :=
  Cutoff.bounded_deriv_energy.choose_spec.2 T x

def wordUpper (M : ℝ) (n : ℕ) : ℝ :=
  1 + M * (2 * Real.pi) + 2 * (M^2 * (160 * n)) * energyLip

theorem wordUpper_pos {M : ℝ} (hM : 0 ≤ M) (n : ℕ) : 0 < wordUpper M n := by
  have hl := energyLip_nonneg
  unfold wordUpper
  positivity

def wordConstants (M : ℝ) (n : ℕ) : Constants where
  depth := 1
  trace := 1
  step := 128
  count := 7200000 * (|M| + 1) + 2
  upper := wordUpper |M| n
  depth_pos := zero_lt_one
  trace_pos := zero_lt_one
  step_pos := by norm_num
  count_pos := by positivity
  upper_pos := wordUpper_pos (abs_nonneg M) n

def wordParameters (n d : ℕ) (t E : ℝ) (hd : 1 ≤ d) (ht : 0 ≤ t) (hE : 0 < E) : Parameters where
  d := d
  p := n + 1
  K := 1 + t + n
  h := 1
  E := E
  hd := by exact_mod_cast hd
  hp := by linarith [Nat.cast_nonneg (α := ℝ) n]
  hK := by linarith [Nat.cast_nonneg (α := ℝ) n]
  hh := le_rfl
  hE := hE

def wordDepth (M : ℝ) (n d : ℕ) (t E : ℝ) : ℝ :=
  (1 + 2 * (16 * 128^2 * (7200000*(M+1)+2)^2 * wordUpper M n / (Real.log 2)^2)) *
    ((d:ℝ)^3 * (n+1)^3 * (1+t+n)^2 * (1+4*E)^3 / E)

variable {M : ℝ} {n d : ℕ} {t E : ℝ}

theorem wordConstants_upper (hM : 0 ≤ M) :
    max (M * (2 * Real.pi)) (2 * (M^2 * (160 * n)) * energyLip) ≤ (wordConstants M n).upper := by
  change _ ≤ wordUpper |M| n
  rw [abs_of_nonneg hM,wordUpper]
  have hl := energyLip_nonneg
  have h₁ : 0 ≤ M * (2 * Real.pi) := by positivity
  have h₂ : 0 ≤ 2 * (M^2 * (160 * n)) * energyLip := by positivity
  exact max_le (by linarith only [h₂]) (by linarith only [h₁])

theorem wordDepth_eq (hM : 0 ≤ M) (hd : 1 ≤ d) (ht : 0 ≤ t) (hE : 0 < E) :
    wordDepth M n d t E = (wordConstants M n).multiplier * (wordParameters n d t E hd ht hE).X := by
  have hu := (wordConstants M n).upper_pos
  have ho : 0 ≤ (wordConstants M n).obstruction := by
    unfold Constants.obstruction
    positivity
  have hl : 1 ≤ 1 + 2 * (wordConstants M n).obstruction := by linarith only [ho]
  rw [Constants.multiplier,show (wordConstants M n).depth = 1 from rfl,
    max_eq_right hl,max_eq_right hl,Parameters.X_formula]
  simp only [wordDepth,Constants.obstruction,wordConstants,wordParameters,abs_of_nonneg hM]

theorem wordDepth_bounds (hM : 0 ≤ M) (hd : 1 ≤ d) (ht : 0 ≤ t) (hE : 0 < E) :
    1 + t + n ≤ wordDepth M n d t E ∧ 1 + 8 * E ≤ wordDepth M n d t E := by
  let b := wordParameters n d t E hd ht hE
  have hm : 1 ≤ (wordConstants M n).multiplier := le_max_left _ _
  have hx : b.X ≤ wordDepth M n d t E := by
    rw [wordDepth_eq hM hd ht hE]
    exact le_mul_of_one_le_left (zero_le_one.trans b.X_one_le) hm
  exact ⟨b.X_bounds.1.trans hx,b.X_bounds.2.trans hx⟩

end
end ZilberPink.PathCover
