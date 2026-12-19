import ZilberPink.OJVandermonde
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Coefficients of the shifted frame columns

A tuple indexed by degree and ambient coordinate represents
a polynomial vector modulo the l-th power of the variable.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

noncomputable section

abbrev Index (l r : ℕ) := Fin l × Fin r
abbrev Frame (r h : ℕ) := ℂ → Matrix (Fin r) (Fin h) ℂ

variable {l r h : ℕ} {a : Fin l → ℂ} {B : Frame r h} {u : ℂ → ℂ}

theorem coeff_shift {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (i j : ℕ) :
    coeff (fun z => z^i * f z) j = if i ≤ j then coeff f (j-i) else 0 := by
  unfold coeff
  have ha : AnalyticAt ℂ (fun z : ℂ => z^i) 0 := analyticAt_id.pow i
  rw [iteratedDeriv_fun_mul ha.contDiffAt hf.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_add_one_iff]
  by_cases hi : i ≤ j
  · rw [if_pos hi, if_pos hi]
    have he : (j.choose i : ℂ) * i.factorial * (j-i).factorial = j.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    apply (div_eq_div_iff (by exact_mod_cast j.factorial_ne_zero)
      (by exact_mod_cast (j-i).factorial_ne_zero)).mpr
    rw [← he]
    ring
  · rw [if_neg hi, if_neg hi, zero_div]

def truncate (l : ℕ) (f : ℂ → Fin r → ℂ) (p : Index l r) : ℂ :=
  coeff (fun z => f z p.2) p.1

def shifted (B : Frame r h) (k : Index l h) (z : ℂ) (i : Fin r) : ℂ :=
  z^k.1.val * B z i k.2

def column (B : Frame r h) (k : Index l h) : Index l r → ℂ := truncate l (shifted B k)

def sampled (a : Fin l → ℂ) (u s : ℂ) (f : ℂ → Fin r → ℂ) (p : Index l r) : ℂ :=
  interpolate a u s (fun z => f z p.2) p.1

def sampledColumn (a : Fin l → ℂ) (u s : ℂ) (B : Frame r h) (k : Index l h) : Index l r → ℂ :=
  sampled a u s (shifted B k)

theorem tendsto_sampled (ha : Function.Injective a) (hu : Scale u) {f : ℂ → Fin r → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    Tendsto (fun s => sampled a (u s) s f) (𝓝[≠] 0) (𝓝 (truncate l f)) :=
  tendsto_pi_nhds.mpr fun p => tendsto_interpolate ha (analyticAt_pi_iff.mp hf p.2) hu p.1

variable (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0)

include hB

theorem analytic_shifted (k : Index l h) : AnalyticAt ℂ (shifted B k) 0 :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_id.pow _).mul (hB i k.2)

theorem column_apply (k : Index l h) (p : Index l r) :
    column B k p = if k.1.val ≤ p.1.val then coeff (fun z => B z p.2 k.2) (p.1.val-k.1.val) else 0 :=
  coeff_shift (hB p.2 k.2) k.1.val p.1.val

theorem tendsto_sampledColumn (ha : Function.Injective a) (hu : Scale u) :
    Tendsto (fun s => sampledColumn a (u s) s B) (𝓝[≠] 0) (𝓝 (column (l := l) B)) :=
  tendsto_pi_nhds.mpr fun k => tendsto_sampled ha hu (analytic_shifted hB k)

theorem independent_columns (hi : LinearIndependent ℂ (B 0).col) :
    LinearIndependent ℂ (column (l := l) B) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hh (k : Fin l) : ∀ j, c (k,j) = 0 := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      apply Fintype.linearIndependent_iff.mp hi (fun j => c (k,j))
      ext i
      have he := congrFun hc (k,i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he ⊢
      rw [Fintype.sum_prod_type, Finset.sum_eq_single k] at he
      · simpa only [column_apply hB, le_refl, ite_true, Nat.sub_self, coeff, iteratedDeriv_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, col_apply] using he
      · intro w _ hw
        refine Finset.sum_eq_zero fun j _ => ?_
        rcases lt_or_gt_of_ne hw with h | h
        · rw [ih w h j, zero_mul]
        · rw [column_apply hB, if_neg (show ¬ w.val ≤ k.val from not_le.mpr h), mul_zero]
      · simp
  exact fun k => hh k.1 k.2

end
end ZilberPink.OrbitDescent.Jet
