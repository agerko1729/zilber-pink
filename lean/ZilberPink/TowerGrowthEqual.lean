import ZilberPink.TowerGrowthControl
import ZilberPink.MixedCuspStrings

/-! # The initial estimate at equal heights -/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open Matrix NormedSpace WeightEstimate DiskMetric Tower Filter

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}
    (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (D : FaceSystem N)
    (m : Tower.Index k → ℤ) (R : ℝ)

include hn

theorem tower_initial : D.intersection [Finset.univ] m ≤ h.growth [] m R := by
  let E := D.chains Finset.univ
  have hm (j : Fin k) : 0 < faceIndex Finset.univ j := by simp [faceIndex]
  obtain ⟨C,hC,he⟩ := h.sector_norm hn hm E 2
  refine D.real_strings hn (by simp) fun l n hnl hg v _ hv hk => ?_
  let u := ((face N Finset.univ)^n).mulVec v
  have hr : (face N Finset.univ).map (starRingEnd ℂ) = face N Finset.univ :=
    hn.rational_ray _ (starRingAut (R := ℂ))
  have hu : star u = u := by unfold u;rw [star_action (real_pow hr _),hv]
  have hs : u ∈ E.level (m Finset.univ) := E.level_mono hg (E.level_pow n (E.level_of_killed hk))
  obtain ⟨L,hL⟩ := E.mem_level_iff_normSq.mp hs
  obtain ⟨b,hb⟩ := eventually_atTop.mp (he.and hL)
  let B := max 2 (max b R)
  have hB : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  refine ⟨B,C*|L|,hB,by positivity,fun y hy z hz t ht => ?_⟩
  let s := y Finset.univ
  have hY : B ≤ s := hy
  have hp := (zero_lt_one.trans hB).trans_le hY
  have hd : (z,t) ∈ sector k d 2 s := by
    refine ⟨ht,fun j => ?_⟩
    have hh : (z j).im = s := hz.heights j
    have hw : |(z j).re| ≤ s := (hz.width j).trans ((le_max_of_le_right (le_max_right ..)).trans hY)
    have ha := Complex.norm_le_abs_re_add_abs_im (z j)
    rw [hh,abs_of_pos hp] at ha
    exact ⟨hh.ge,ha.trans (by linarith only [hw])⟩
  obtain ⟨he,hg⟩ := hb s ((le_max_of_le_right (le_max_left ..)).trans hY)
  change sq w a Q (H (z,t)) u ≤ C*|L| * s^(m Finset.univ)
  rw [mul_assoc,mul_comm |L|]
  exact (he _ hd u hu).2.trans (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))) hC.le)

end ZilberPink.Coordinates.JointCusp.Pencils
