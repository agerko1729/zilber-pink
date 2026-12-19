import ZilberPink.LineApproxFactor
import ZilberPink.LineApproxDirichlet

/-!
# Approximation at a prescribed complex depth

No asymptotic parameters occur in this estimate.
Its only Diophantine hypothesis tests polynomials
of bounded degree and logarithmic Mahler measure.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

theorem exists_root_of_tests {L H B : ℝ} {t : ℂ} (hL : 0 ≤ L) (hH : 0 ≤ H) (hB : 1 ≤ B)
    (hb : 4*L ≤ B^2) (hbh : 2*L ≤ B*H) (ht : ‖t‖ ≤ Real.exp B)
    (hh : ∀ f : Polynomial ℤ, f ≠ 0 → size f ≤ H → Real.exp (-B) ≤ ‖(poly f).eval t‖) :
    ∃ (f : Polynomial ℤ) (z : ℂ), Irreducible f ∧ f.natDegree ≠ 0 ∧ size f ≤ 1111*B ∧
      (poly f).eval z = 0 ∧ ‖t-z‖ < Real.exp (-L) := by
  let m := ⌈100*B⌉₊
  have hm : 100*B ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < 100*B+1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 20 ≤ m := Nat.cast_le.mp (show ((20:ℕ):ℝ) ≤ m by push_cast; linarith)
  have hpow : Real.exp B ≤ (2:ℝ)^m := by
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [Real.log_pow]
    nlinarith only [Real.log_two_gt_d9,hm,hB]
  obtain ⟨q,hq,hs,he⟩ := exists_tiny_value hp (ht.trans hpow)
  have he' : ‖(poly q).eval t‖ < Real.exp (-B*size q) := by
    refine he.trans_le (Real.exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hB),
      mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) m),sq_nonneg (m:ℝ)]
  have h₀ : Real.sqrt L ≤ B/2 := (Real.sqrt_le_iff).mpr ⟨by linarith,by linarith⟩
  have h₁ : L ≤ (B - Real.sqrt L) * H := by linarith [mul_le_mul_of_nonneg_right h₀ hH]
  have h₂ (f : Polynomial ℤ) (hf : Irreducible f) (hd : f.natDegree ≠ 0) (hc : size f ≤ H) : Lower B t f := by
    have hd' : (1:ℝ) ≤ f.natDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    refine le_trans ?_ (hh f hf.ne_zero hc)
    exact Real.exp_le_exp.mpr (by nlinarith only [hd'.trans (degree_le_size hf.ne_zero),hB])
  obtain ⟨f,z,hf,hd,hs',hz,hz'⟩ := exists_near_factor hL (by linarith) h₁ h₂ hq he'
  exact ⟨f,z,hf,hd,by linarith,hz,hz'⟩

end
end ZilberPink.Precision.LineApprox
