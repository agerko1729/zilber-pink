import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplacian mass along the chain in §3.3

We use the explicit lower bound for the flux coefficient in place of its
minimum on the energy band. The chain is indexed by visits, so no bounded
multiplicity of the lifted disks is required.
-/

namespace ZilberPink.Energy

/-- Coefficient of the squared gradient of log energy in (energy-flux). -/
noncomputable def flux (x : ℝ) : ℝ := 2 * x / (1 + x) ^ 3

/-- A uniform lower bound on the entire band visited by the chain. -/
noncomputable def weight (E : ℝ) : ℝ := E / (1 + 4 * E) ^ 3

theorem weight_pos {E : ℝ} (hE : 0 < E) : 0 < weight E := by
  unfold weight
  positivity

theorem weight_le_flux {E x : ℝ} (hE : 0 < E) (hlo : E / 2 ≤ x) (hhi : x ≤ 4 * E) :
    weight E ≤ flux x := by
  have hx : 0 < x := by linarith
  unfold weight flux
  gcongr
  linarith

/-- The large-energy transition used in (mass-upper). -/
theorem transition_bound {A x : ℝ} (hA : 0 < A) (hlo : A / 2 ≤ x) :
    x / (1 + x) ^ 2 ≤ 2 / A := by
  have hx : 0 < x := by linarith
  apply (div_le_div_iff₀ (by positivity) hA).2
  nlinarith

/-- The center estimate and the small oscillation on a disk give the energy
band used in (energy-flux). -/
theorem in_band {E y x : ℝ} (hE : 0 < E) (hx : 0 < x) (hy : E ≤ y) (hy' : y ≤ 2 * E)
    (hosc : |Real.log x - Real.log y| ≤ Real.log 2 / 8) :
    E / 2 ≤ x ∧ x ≤ 4 * E := by
  have hy0 : 0 < y := hE.trans_le hy
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hosc
  have hlo : y ≤ 2 * x := by
    apply (Real.log_le_log_iff hy0 (by positivity)).1
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith
  have hhi : x ≤ 2 * y := by
    apply (Real.log_le_log_iff hx (by positivity)).1
    rw [Real.log_mul (by norm_num) hy0.ne']
    linarith
  constructor <;> linarith

/-- Local analytic data of the lifted chain on the doubling subarc. `last + 1`
counts visits. `mean` is the disk average of log energy and `dirichlet` its
Dirichlet integral. `localMass` bounds each integral separately. -/
structure DiskChain (E I B : ℝ) where
  last : ℕ
  mean : ℕ → ℝ
  dirichlet : ℕ → ℝ
  start : |mean 0 - Real.log E| ≤ Real.log 2 / 8
  finish : |mean last - Real.log (2 * E)| ≤ Real.log 2 / 8
  dirichlet_nonneg : ∀ i ≤ last, 0 ≤ dirichlet i
  localMass : ∀ i ≤ last, weight E * dirichlet i ≤ I
  adjacent : ∀ i < last, |mean (i + 1) - mean i| ≤
    B * (Real.sqrt (dirichlet i) + Real.sqrt (dirichlet (i + 1)))

theorem DiskChain.gap {E I B : ℝ} (s : DiskChain E I B) (hE : 0 < E) :
    Real.log 2 / 2 ≤ s.mean s.last - s.mean 0 := by
  have h₁ := (abs_le.mp s.start).2
  have h₂ := (abs_le.mp s.finish).1
  rw [Real.log_mul (by norm_num) hE.ne'] at h₂
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

theorem DiskChain.mass_nonneg {E I B : ℝ} (s : DiskChain E I B) (hE : 0 < E) :
    0 ≤ I :=
  (mul_nonneg (weight_pos hE).le (s.dirichlet_nonneg 0 (Nat.zero_le _))).trans
    (s.localMass 0 (Nat.zero_le _))

/-- Telescoping uses an upper bound per visit, even if all visits overlap. -/
theorem DiskChain.telescope {E I B : ℝ} (s : DiskChain E I B) (hE : 0 < E) (hB : 0 ≤ B) :
    Real.log 2 / 2 ≤ (s.last + 1 : ℕ) * (2 * B * Real.sqrt (I / weight E)) := by
  have hroot (i : ℕ) (hi : i ≤ s.last) :
      Real.sqrt (s.dirichlet i) ≤ Real.sqrt (I / weight E) := by
    apply Real.sqrt_le_sqrt
    exact (le_div_iff₀ (weight_pos hE)).2 (by simpa [mul_comm] using s.localMass i hi)
  let L := 2 * B * Real.sqrt (I / weight E)
  have hstep (i : ℕ) (hi : i < s.last) : s.mean (i + 1) - s.mean i ≤ L := by
    calc
      _ ≤ B * (Real.sqrt (s.dirichlet i) + Real.sqrt (s.dirichlet (i + 1))) :=
        (le_abs_self _).trans (s.adjacent i hi)
      _ ≤ B * (Real.sqrt (I / weight E) + Real.sqrt (I / weight E)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hroot i hi.le) (hroot _ hi)) hB
      _ = L := by unfold L; ring
  have hall (i : ℕ) (hi : i ≤ s.last) : s.mean i - s.mean 0 ≤ (i : ℝ) * L := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := ih (Nat.le_of_succ_le hi)
      have hs := hstep i hi
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  refine ((s.gap hE).trans (hall _ le_rfl)).trans ?_
  have hL : 0 ≤ L := by unfold L; positivity
  exact mul_le_mul_of_nonneg_right (by simp) hL

/-- Cross-multiplied version of (mass-lower), using the explicit weight. -/
theorem DiskChain.mass_lower {E I B : ℝ} (s : DiskChain E I B)
    (hE : 0 < E) (hB : 0 ≤ B) :
    (Real.log 2) ^ 2 * weight E ≤ 16 * B ^ 2 * ((s.last + 1 : ℕ) : ℝ) ^ 2 * I := by
  have hw := weight_pos hE
  have hI := s.mass_nonneg hE
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := s.telescope hE hB
  have hs : (Real.log 2 / 2) ^ 2 ≤
      (((s.last + 1 : ℕ) : ℝ) * (2 * B * Real.sqrt (I / weight E))) ^ 2 := by
    gcongr
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
  calc
    _ = 4 * (Real.log 2 / 2) ^ 2 * weight E := by ring
    _ ≤ 4 * (((s.last + 1 : ℕ) : ℝ) ^ 2 * ((2 * B) ^ 2 * (I / weight E))) * weight E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hw.le
    _ = 16 * B ^ 2 * ((s.last + 1 : ℕ) : ℝ) ^ 2 * ((I / weight E) * weight E) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hw.ne']

end ZilberPink.Energy
