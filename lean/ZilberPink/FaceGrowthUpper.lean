import ZilberPink.FaceGrowthBox
import ZilberPink.FaceGrowthElevate

/-! # Sharp upper bounds on a common filtration with arbitrary height ratios -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Matrix Filter NormedSpace Set WeightEstimate

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {D : Chains (generator N (index 1))}
    (h : JointCusp.Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hc : CommonWeights N D)

include h hn hc

theorem common_upper (R : ℝ) :
    ∃ b C : ℝ, 1 < b ∧ 0 < C ∧ ∀ t z y, Box z b t R → ‖y‖ ≤ 1/2 → D.Upper w a Q (H (z,y)) t C := by
  obtain ⟨C,hC,hh⟩ := h.sector_norm hn (fun _ => zero_lt_one) D 2
  obtain ⟨b,hb⟩ := eventually_atTop.mp hh
  obtain ⟨P,hP,hp⟩ := hc.elevate (w := w) (a := a) (Q := Q) hn
  let B := max 2 (max b (R+k))
  have hB : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  have ht : 0 < B := zero_lt_one.trans hB
  have hP' := zero_lt_one.trans_le hP
  have aux (n : ℕ) : ∀ (K t : ℝ) (z : Vec k) (y : Vec d), K+n ≤ B → Box z B t K → ‖y‖ ≤ 1/2 →
      (below z t).card ≤ n → D.Upper w a Q (H (z,y)) t (P^n*C) := by
    induction n with
    | zero =>
      intro K t z y hK hz hy he
      have h₀ : below z t = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
      have hs : (z,y) ∈ sector k d 2 t := by
        refine ⟨hy,fun i => ⟨le_of_not_gt fun hi => ?_,?_⟩⟩
        · have hv := mem_below.mpr hi
          rw [h₀] at hv
          exact Finset.notMem_empty _ hv
        exact (hz.norm_le ht.le _).trans (by linarith only [hK,hz.height])
      have ht' : b ≤ t := (le_max_of_le_right (le_max_left ..)).trans hz.height
      rw [pow_zero,one_mul]
      exact fun v hv => (hb _ ht' _ hs _ hv).2
    | succ n ih =>
      intro K t z y hK hz hy he
      rw [Nat.cast_succ] at hK
      by_cases hne : (below z t).Nonempty
      · obtain ⟨I,u,s,hi,hs,hs',hu,hz',ha⟩ := hz.step ht hne
        have hy' : y ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))
        have hf := h.face_shift hn I u hu hy'
        have hh (x : ℂ) (hx : x.im = s) (hx' : |x.re| ≤ 1) : D.Upper w a Q (H (rayAt I u x,y)) s (P^n*C) := by
          obtain ⟨h₁,h₂⟩ := ha x hx hx'
          exact ih _ _ _ _ (by linarith only [hK]) h₁ hy (by omega)
        have hg := hp I hi hf (hB.trans_le hs) (by positivity : 0 ≤ P^n*C) hh
          ((t:ℂ)*Complex.I) (by simpa using hs'.le) (by simp)
        simpa only [hz',Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,
          mul_one,mul_zero,add_zero,pow_succ',mul_assoc] using hg
      have he' : (below z t).card ≤ n := by rw [Finset.not_nonempty_iff_eq_empty.mp hne];simp
      have hf := ih _ _ _ _ (by linarith only [hK]) hz hy he'
      intro v hv
      exact (hf v hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (by omega)) hC.le) (D.normSq_nonneg (ht.le.trans hz.height) _))
  refine ⟨B,P^k*C,hB,by positivity,fun t z y hz hy => aux k R t z y (le_max_of_le_right (le_max_right ..)) hz hy ?_⟩
  simpa using Finset.card_le_univ (below z t)

end ZilberPink.Coordinates.JointCusp.Pencils
