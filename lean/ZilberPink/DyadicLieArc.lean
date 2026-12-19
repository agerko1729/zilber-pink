import ZilberPink.DyadicLieSeries
import ZilberPink.RealLieArc
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# An exponential arc with integral velocity in two coefficient fields

At every prime the scalar series converge absolutely on a sufficiently
small disk. Their coefficients agree with the complex exponential.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set Filter NormedSpace RationalSeries
open scoped Topology
noncomputable section

variable {r p : ℕ} [Fact p.Prime]

abbrev Square (r : ℕ) (K : Type*) := Matrix (Fin r) (Fin r) K

def coeff (X : Square r ℤ) (i j : Fin r) (n : ℕ) : ℚ :=
  ((X ^ n) i j : ℚ) / n.factorial

def disk (p : ℕ) [Fact p.Prime] : Set ℚ_[p] := {t | ‖t‖ * p < 1}

theorem disk_mem : disk p ∈ 𝓝 0 :=
  (isOpen_lt (continuous_norm.mul continuous_const) continuous_const).mem_nhds (by simp)

def arc (X : Square r ℤ) (t : ℚ_[p]) : Square r ℚ_[p] :=
  fun i j => ∑' n, t ^ n * (coeff X i j n : ℚ_[p])

private theorem norm_inv_factorial (n : ℕ) : ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ) ^ n := by
  have hn : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [norm_inv,Padic.norm_eq_zpow_neg_valuation hn,Padic.valuation_natCast,zpow_neg,inv_inv,zpow_natCast]
  exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (padicValNat_factorial_le p n)

theorem expands_arc (X : Square r ℤ) (i j : Fin r) :
    Expands (disk p) (fun t => arc X t i j) (coeff X i j) := by
  intro t ht
  have h : Summable (fun n => ‖t ^ n * (coeff X i j n : ℚ_[p])‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) ht)
    intro n
    rw [coeff,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,div_eq_mul_inv,norm_mul,norm_pow,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans (norm_inv_factorial _)
  exact ⟨h.of_norm.hasSum,h⟩

theorem arc_zero (X : Square r ℤ) : arc X (0 : ℚ_[p]) = 1 := by
  ext i j
  unfold arc
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn,zero_mul])]
  simp [coeff,Matrix.one_apply,apply_ite]

theorem continuousAt_arc (X : Square r ℤ) : ContinuousAt (arc X) (0 : ℚ_[p]) := by
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ((expands_arc X i j).series disk_mem).analyticAt.continuousAt

open scoped Matrix.Norms.Frobenius in
theorem common (X : Square r ℤ) (i j : Fin r) :
    Common univ (disk p)
      (fun t : ℂ => exp (t • X.map (Int.castRingHom ℂ)) i j) (fun t => arc X t i j) := by
  refine ⟨coeff X i j,?_,expands_arc X i j⟩
  intro t _
  let e := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have hs := e.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (t • X.map (Int.castRingHom ℂ)))
  have he (n : ℕ) : e ((n.factorial : ℂ)⁻¹ • (t • X.map (Int.castRingHom ℂ)) ^ n) =
      t ^ n * (coeff X i j n : ℂ) := by
    rw [smul_pow,← Matrix.map_pow,coeff,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
    change (n.factorial : ℂ)⁻¹ * (t ^ n * ((X ^ n) i j : ℂ)) = _
    ring
  have h : HasSum (fun n => t ^ n * (coeff X i j n : ℂ))
      (exp (t • X.map (Int.castRingHom ℂ)) i j) := by
    simp only [he] at hs
    exact hs
  exact ⟨h,h.summable.norm⟩

end
end ZilberPink.Coordinates.PadicLie
