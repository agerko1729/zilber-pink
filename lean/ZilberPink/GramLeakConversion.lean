import ZilberPink.GramLeakScalar
import ZilberPink.GramLeakScalarNorm

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix FrameTaylor
variable {I : Type} [Fintype I] [DecidableEq I] {d l k : ℕ} {R : ℝ}

/-- The two mode counts are both at most k. -/
def allowance (I : Type) [Fintype I] (R : ℝ) (k : ℕ) : ℝ :=
  Fintype.card (Modes I k) * ((2*k:ℕ) * Real.log (4*R) + Real.log 2 / 2)

private theorem allowance_bound (X : Frame I) (hR : 1 ≤ R) (hd : d ≤ k) (hl : l ≤ k)
    {B : Matrix (Fin d) (Fin l) ℂ} (hB : ∀ i j, ‖B i j‖ ≤ (2*R)^(d+l)) :
    leak (onModes I B) (copies l X) (copies d X) ≤ allowance I R k := by
  have hb := scalar_leak X (by linarith : 1 ≤ 2*R) hB
  rw [show 2*(2*R)=4*R by ring] at hb
  have hc : Fintype.card (Modes I d) ≤ Fintype.card (Modes I k) := by
    simp only [Modes,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hd
  have he : 0 ≤ Real.log (4*R) := Real.log_nonneg (by linarith)
  refine hb.trans (mul_le_mul (Nat.cast_le.mpr hc) ?_ (by positivity) (Nat.cast_nonneg _))
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) he) _

private theorem binomial_bound {s : ℂ} (hR : 1 ≤ R) (hs : ‖s‖ ≤ R) (d j : ℕ) :
    ‖(d.choose j : ℂ) * s^(d-j)‖ ≤ (2*R)^d := by
  rw [norm_mul,Complex.norm_natCast,norm_pow,mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast Nat.choose_le_two_pow d j
  exact (pow_le_pow_left₀ (norm_nonneg _) hs _).trans (pow_le_pow_right₀ hR (Nat.sub_le _ _))

theorem shift_bound (X : Frame I) (hR : 1 ≤ R) {p q : ℂ} (hs : ‖q-p‖ ≤ R) (hd : d ≤ k) (hl : l ≤ k) :
    leak (shift I p q l d) (copies l X) (copies d X) ≤ allowance I R k := by
  rw [shift_modes]
  refine allowance_bound X hR hd hl fun i j => ?_
  exact (binomial_bound hR hs j i).trans (pow_le_pow_right₀ (by linarith) (by omega))

private theorem shifted (s : ℂ) (d j : ℕ) :
    OrbitDescent.Jet.coeff (fun t => (s+t)^d) j = (d.choose j:ℂ)*s^(d-j) := by
  unfold OrbitDescent.Jet.coeff
  rw [iteratedDeriv_comp_const_add j (fun t => t^d) s]
  simp only [add_zero,iteratedDeriv_pow,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hj : (j.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp

theorem mult_bound (X : Frame I) (hR : 1 ≤ R) {s : ℂ} (hs : ‖s‖ ≤ R) (hd : d ≤ l) :
    leak (mult I (fun t => (s+t)^d) l) (copies l X) (copies l X) ≤ allowance I R l := by
  refine allowance_bound X hR le_rfl le_rfl fun i j => ?_
  unfold coefficients
  split
  · rw [shifted]
    exact (binomial_bound hR hs d _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  · simp only [norm_zero]
    positivity

theorem scale_bound (X : Frame I) (hR : 1 ≤ R) {s : ℂ} (hs : ‖s‖ ≤ R)
    (hd : d ≤ k) (f : Fin d → ℕ) (hf : ∀ i, f i ≤ d) :
    leak (scale I (fun i => s^(f i))) (copies d X) (copies d X) ≤ allowance I R k := by
  refine allowance_bound X hR hd hd fun i j => ?_
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hs.trans (by linarith : R ≤ 2*R)) _).trans
      (pow_le_pow_right₀ (by linarith) ((hf i).trans (by omega)))
  · rw [diagonal_apply_ne _ he,norm_zero]
    positivity

end
end ZilberPink.GramLeak
