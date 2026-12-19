import ZilberPink.WeilBandWeil

/-! # Determinants of the one-variable rescaling operators -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Matrix WeightEstimate SplitLimit WeilBand

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N : Mat r}

theorem dilation_det (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    (h : Relations w a Q B N D.Y) (n : ℕ) : ‖(D.change hr n).l.det‖ = 1 := by
  let g := D.change hr n
  let C := weil w a B
  have he := congrArg Matrix.det (weil_change D hr h n)
  rw [det_mul,det_mul,mul_comm] at he
  have hc : C.det ≠ 0 := by
    have hx := congrArg Matrix.det (weil_cancel (w := w) (a := a) h.pol.basis)
    rw [det_mul,det_one] at hx
    exact left_ne_zero_of_mul_eq_one hx
  have hh : g.v.det = g.l.det := mul_left_cancel₀ hc he
  have hp : g.l.det * g.l.det = 1 := by
    calc
      _ = g.l.det * g.v.det := by rw [hh]
      _ = 1 := by rw [← det_mul,g.lv,det_one]
  have ht := congrArg norm hp
  rw [norm_mul,norm_one] at ht
  change ‖g.l.det‖ = 1
  nlinarith only [ht,norm_nonneg g.l.det]

theorem diagonal_power (y : ℝ) (hy : 0 < y) (j : Fin r → ℤ) :
    ‖(diagonal (fun i => (y:ℂ)^(j i))).det‖ = y^(∑ i, j i) := by
  have he (s : Finset (Fin r)) : y^(∑ i ∈ s, j i) = ∏ i ∈ s, y^(j i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ hy.ne',ih]
  simp only [det_diagonal,norm_prod,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,he]

end ZilberPink.Coordinates.JointCusp.Corner
