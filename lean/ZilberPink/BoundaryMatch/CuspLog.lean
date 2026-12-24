import ZilberPink.CommonPole.RationalGerms
import ZilberPink.AndreModularBranch

/-! Near a simultaneous pole, the inverse nome has the form s u(s) with u(0) = 1.
The logarithm of the ratio of two nome powers is regular in the two inverse
invariants and the error in their power ratio. -/

namespace ZilberPink.Legendre.CM.TwoPoles

open Node Filter
open scoped Topology
noncomputable section

private theorem nome_eq {z w : ℂ} : q z = q w ↔ ∃ l : ℤ, z = w + l := by
  rw [q_exp, q_exp, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun l => ?_
  change κ * z = κ * w + l * κ ↔ _
  rw [mul_comm (l : ℂ), ← mul_add, mul_right_inj' κ_ne]

private theorem lifts {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (h₀ : u 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s * u s → Andre.j z = s⁻¹) :
    ∀ᶠ s in 𝓝 0, s ≠ 0 → ∃ w : ℂ,
      q w = s * u s ∧ Andre.j w = s⁻¹ ∧ 1 ≤ w.im ∧ |w.re| ≤ 1 := by
  have hn := hu.continuousAt.eventually_ne (show u 0 ≠ 0 by simp [h₀])
  have hc : ContinuousAt (fun s : ℂ => ‖s * u s‖) 0 :=
    (continuousAt_id.mul hu.continuousAt).norm
  have hb := hc.tendsto.eventually (gt_mem_nhds
    (show ‖0 * u 0‖ < Real.exp (-(2 * Real.pi)) by simp [Real.exp_pos]))
  filter_upwards [hn, hb, hj] with s hs hb hj hs'
  let z := Complex.log (s * u s) / κ
  let w := z - (⌊z.re⌋ : ℤ)
  have hq : q w = s * u s := by
    rw [show q w = q z from nome_eq.mpr ⟨-⌊z.re⌋, by simp [w, sub_eq_add_neg]⟩,
      q_exp]
    unfold z
    rw [mul_div_cancel₀ _ κ_ne, Complex.exp_log (mul_ne_zero hs' hs)]
  have hi : 1 ≤ w.im := by
    rw [← hq, q_exp, Complex.norm_exp, Real.exp_lt_exp, κ] at hb
    simp [Complex.mul_re, Complex.mul_im] at hb
    nlinarith only [hb, Real.pi_pos]
  refine ⟨w, hq, hj w (zero_lt_one.trans_le hi) hq, hi, ?_⟩
  change |Int.fract z.re| ≤ 1
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

private abbrev Args := ℂ × ℂ × ℂ

private def ratio (u : ℂ → ℂ) (m n : ℕ) (s : Args) : ℂ :=
  (1 + s.2.2) * u s.1 ^ m / u s.2.1 ^ n

private theorem log_bound {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (h₀ : u 0 = 1)
    (m n : ℕ) : ∃ K : ℝ, 0 < K ∧
      ∀ᶠ s in 𝓝 0, ‖Complex.log (ratio u m n s) / κ‖ ≤ K * ‖s‖ := by
  have hr : ratio u m n 0 = 1 := by simp [ratio, h₀]
  have ha : AnalyticAt ℂ (ratio u m n) 0 :=
    ((analyticAt_const.add (analyticAt_snd.comp analyticAt_snd)).mul
      ((hu.comp_of_eq analyticAt_fst rfl).pow m)).div
      ((hu.comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl).pow n) (by simp [h₀])
  have hf : AnalyticAt ℂ (fun s => Complex.log (ratio u m n s) / κ) 0 :=
    (ha.clog (by simp [hr])).div analyticAt_const κ_ne
  obtain ⟨K, hK, hk⟩ := hf.differentiableAt.isBigO_sub.exists_pos
  exact ⟨K, hK, by simpa [hr] using hk.bound⟩

private theorem nome_sub (w v : ℂ) (m n : ℕ) :
    q (m * w - n * v) = q w ^ m / q v ^ n := by
  simp only [q_exp, mul_sub, mul_left_comm κ, Complex.exp_sub, Complex.exp_nat_mul]

/-- Two large invariants whose powers agree to relative accuracy ε admit lifts
whose weighted difference is within Cε of a bounded integer. -/
theorem cusp_log (m n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ {x y : ℂ} {ε : ℝ}, x ≠ 0 → y ≠ 0 →
      ‖x⁻¹‖ ≤ ε → ‖y⁻¹‖ ≤ ε → ‖y^n / x^m - 1‖ ≤ ε → ε ≤ δ →
      ∃ w v : ℂ, Andre.j w = x ∧ Andre.j v = y ∧ 1 ≤ w.im ∧ 1 ≤ v.im ∧
        |w.re| ≤ 1 ∧ |v.re| ≤ 1 ∧ ∃ l : ℤ, |(l : ℝ)| ≤ C ∧
          ‖(m : ℂ) * w - (n : ℂ) * v - l‖ ≤ C * ε := by
  obtain ⟨u, hu, h₀, hj⟩ := rational_cusp
  obtain ⟨a, ha, hb⟩ := Metric.eventually_nhds_iff.mp (lifts hu.analytic h₀ hj)
  obtain ⟨K, hK, hk⟩ := log_bound hu.analytic h₀ m n
  obtain ⟨b, hb', hd⟩ := Metric.eventually_nhds_iff.mp hk
  let C := 1 + (m : ℝ) + n + K
  refine ⟨min 1 (min a b / 2), C, by positivity, by unfold C; linarith, ?_⟩
  intro x y ε hx hy he₁ he₂ he₃ he
  have hε := (norm_nonneg _).trans he₁
  have he' : ε < min a b :=
    (he.trans (min_le_right ..)).trans_lt (half_lt_self (lt_min ha hb'))
  have hea := he'.trans_le (min_le_left a b)
  simp only [dist_zero_right] at hb hd
  obtain ⟨w, hw, hwj, hwi, hwr⟩ := hb (he₁.trans_lt hea) (inv_ne_zero hx)
  obtain ⟨v, hv, hvj, hvi, hvr⟩ := hb (he₂.trans_lt hea) (inv_ne_zero hy)
  let s : Args := (x⁻¹, y⁻¹, y^n / x^m - 1)
  have hs : ‖s‖ ≤ ε := max_le he₁ (max_le he₂ he₃)
  let t := Complex.log (ratio u m n s) / κ
  have ht : ‖t‖ ≤ K * ε :=
    (hd (hs.trans_lt (he'.trans_le (min_le_right ..)))).trans
      (mul_le_mul_of_nonneg_left hs hK.le)
  have hr : q (m * w - n * v) = ratio u m n s := by
    rw [nome_sub, hw, hv]
    simp only [ratio, s, mul_pow, inv_pow, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hq : q (m * w - n * v) = q t := by
    unfold t
    rw [q_exp (Complex.log _ / κ), mul_div_cancel₀ _ κ_ne, ← hr, Complex.exp_log (q_ne _)]
  obtain ⟨l, hl⟩ := nome_eq.mp hq
  rw [inv_inv] at hwj hvj
  refine ⟨w, v, hwj, hvj, hwi, hvi, hwr, hvr, l, ?_, ?_⟩
  · have htr : |t.re| ≤ K := (Complex.abs_re_le_norm t).trans
      (ht.trans (mul_le_of_le_one_right hK.le (he.trans (min_le_left ..))))
    have hreal := congrArg Complex.re hl
    simp [Complex.mul_re] at hreal
    rw [abs_le] at hwr hvr htr ⊢
    unfold C
    constructor <;> nlinarith
  · rw [hl, add_sub_cancel_right]
    exact ht.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) hε)

end
end ZilberPink.Legendre.CM.TwoPoles
