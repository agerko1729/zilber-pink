import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight
import ZilberPink.LowHeight

/-!
# Affine heights of partial derivatives

A coefficient of a formal partial derivative is an original
coefficient multiplied by an integer at most the original degree,
or zero. This operation preserves low affine height. The field
and embedding for each polynomial are unchanged.
-/

namespace ZilberPink

open Filter

variable {l : Filter ℕ} {u b c : ℕ → ℕ}

theorem subpower_const (hu : Tendsto u l atTop) (n : ℕ) : Subpower l (fun _ => n) u :=
  fun k => hu.eventually (eventually_ge_atTop (n ^ k))

theorem Subpower.pow (hb : Subpower l b u) (k : ℕ) : Subpower l (fun n => b n ^ k) u := by
  intro j
  simpa only [pow_mul] using hb (k * j)

theorem Subpower.max (hb : Subpower l b u) (hc : Subpower l c u) :
    Subpower l (fun n => max (b n) (c n)) u := by
  intro k
  filter_upwards [hb k, hc k] with n h₁ h₂
  rcases le_total (b n) (c n) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Subpower.mul (hb : Subpower l b u) (hc : Subpower l c u) :
    Subpower l (fun n => b n * c n) u := by
  intro k
  filter_upwards [(hb.max hc).pow 2 k] with n hn
  refine le_trans (Nat.pow_le_pow_left ?_ k) hn
  rw [pow_two]
  exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

theorem Subpower.add (hu : Tendsto u l atTop) (hb : Subpower l b u) (hc : Subpower l c u) :
    Subpower l (fun n => b n + c n) u := by
  intro k
  filter_upwards [((hb.max hc).mul (subpower_const hu 2)) k] with n hn
  exact le_trans (Nat.pow_le_pow_left (by omega) k) hn

namespace Precision

open MvPolynomial

variable {I K : Type} [Field K] [NumberField K]

/-- Absolute affine logarithmic height in base-two units. -/
def HeightLE (x : K) (h : ℕ) : Prop :=
  Height.logHeight₁ x ≤ (h : ℝ) * Module.finrank ℚ K * Real.log 2

namespace HeightLE

variable {x y : K} {h k : ℕ}

theorem mono (hx : HeightLE x h) (hh : h ≤ k) : HeightLE x k := by
  unfold HeightLE at *
  refine hx.trans ?_
  gcongr

theorem zero (h : ℕ) : HeightLE (0 : K) h := by
  simp only [HeightLE, Height.logHeight₁_zero]
  positivity

theorem one (h : ℕ) : HeightLE (1 : K) h := by
  simp only [HeightLE, Height.logHeight₁_one]
  positivity

theorem neg (hx : HeightLE x h) : HeightLE (-x) h := by
  simpa only [HeightLE, Height.logHeight₁_neg] using hx

theorem add (hx : HeightLE x h) (hy : HeightLE y k) : HeightLE (x + y) (h + k + 1) := by
  unfold HeightLE at *
  apply (Height.logHeight₁_add_le x y).trans
  rw [NumberField.totalWeight_eq_finrank, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

theorem mul (hx : HeightLE x h) (hy : HeightLE y k) : HeightLE (x * y) (h + k) := by
  unfold HeightLE at *
  rw [Nat.cast_add, add_mul, add_mul]
  exact (Height.logHeight₁_mul_le x y).trans (add_le_add hx hy)

theorem natCast (n : ℕ) : HeightLE (n : K) n := by
  induction n with
  | zero => simpa using zero (K := K) 0
  | succ n ih => simpa using ih.add (one 0)

end HeightLE

section Partial

omit [NumberField K]

theorem coeff_pderiv (i : I) (f : MvPolynomial I K) (e : I →₀ ℕ) :
    (pderiv i f).coeff e = f.coeff (e + Finsupp.single i 1) *
      ((e + Finsupp.single i 1 : I →₀ ℕ) i : K) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f q hf hq => rw [map_add, coeff_add, coeff_add, hf, hq, add_mul]
  | monomial s a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases he : s = e + Finsupp.single i 1
    · subst s
      rw [add_tsub_cancel_right, if_pos rfl, if_pos rfl]
    rw [if_neg he, zero_mul]
    by_cases hs : s i = 0
    · simp [hs]
    have hn : s - Finsupp.single i 1 ≠ e := by
      intro hh
      exact he (hh ▸ (Finsupp.sub_add_single_one_cancel hs).symm)
    rw [if_neg hn]

theorem totalDegree_pderiv_le (i : I) (f : MvPolynomial I K) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coeff_pderiv] at hc
  have hd := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  change (e + Finsupp.single i 1).degree ≤ f.totalDegree at hd
  rw [map_add, Finsupp.degree_single] at hd
  exact (Nat.le_succ e.degree).trans hd

end Partial

theorem height_pderiv_le {f : MvPolynomial I K} {h D : ℕ} (hd : f.totalDegree ≤ D)
    (hh : ∀ e, HeightLE (f.coeff e) h) (i : I) (e : I →₀ ℕ) :
    HeightLE ((pderiv i f).coeff e) (h + D) := by
  classical
  rw [coeff_pderiv]
  let a := e + Finsupp.single i 1
  change HeightLE (f.coeff a * (a i : K)) (h + D)
  by_cases ha : a ∈ f.support
  · have hi : a i ≤ D := (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree f i).trans hd)
    exact (hh a).mul ((HeightLE.natCast (a i)).mono hi)
  · rw [notMem_support_iff.mp ha, zero_mul]
    exact HeightLE.zero _

/-- Partial differentiation preserves low arithmetic costs. -/
theorem LowHeight.pderiv {f : ℕ → MvPolynomial I ℂ} (hf : LowHeight l u f)
    (hu : Tendsto u l atTop) (i : I) : LowHeight l u (fun n => MvPolynomial.pderiv i (f n)) := by
  obtain ⟨D, d, h, hD, hd, hh, hrep⟩ := hf
  refine ⟨D, d, fun n => h n + D n, hD, hd, hh.add hu hD, ?_⟩
  filter_upwards [hrep] with n hn
  obtain ⟨K, hK, hF, σ, q, hk, hq, hc, he⟩ := hn
  letI := hK
  letI := hF
  refine ⟨K, hK, hF, σ, MvPolynomial.pderiv i q, hk, (totalDegree_pderiv_le i q).trans hq,
    height_pderiv_le hq hc i, ?_⟩
  rw [he, pderiv_map]

end Precision
end ZilberPink
