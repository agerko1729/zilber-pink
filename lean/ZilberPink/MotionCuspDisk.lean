import ZilberPink.MotionCuspScale
import ZilberPink.SchottkyDisk

/-!
# Disks attaining the explicit speed

Use a linear disk up to the nearest puncture, a disk
in a punctured coordinate neighborhood, or the reciprocal
of such a disk at infinity.
-/

namespace ZilberPink.Energy.Cutoff.CuspScale

open Metric Set

variable {P : Finset ℂ} (B : CuspScale P)

private theorem exterior_disk {x : ℂ} {R : ℝ} (hR : 0 < R) (hx : R < ‖x‖) :
    ∃ T : ℂ → ℂ, T 0 = x ∧ (∀ z ∈ ball (0:ℂ) 1, R < ‖T z‖) ∧
      DifferentiableOn ℂ T (ball 0 1) ∧ ‖deriv T 0‖ = 2 * ‖x‖ * Real.log (‖x‖/R) := by
  have h₀ := hR.trans hx
  have hn := norm_pos_iff.mp h₀
  have ht : x⁻¹ ∈ ball (0:ℂ) R⁻¹ := by rw [mem_ball_zero_iff,norm_inv]; gcongr
  obtain ⟨T,he,hm,hT,hd⟩ := Schottky.exists_punctured_disk ht (inv_ne_zero hn)
  have hne (z) (hz : z ∈ ball (0:ℂ) 1) : T z ≠ 0 := (hm hz).2
  have hs (z) (hz : z ∈ ball (0:ℂ) 1) : R < ‖(T z)⁻¹‖ := by
    have hh := mem_ball_zero_iff.mp (hm hz).1
    rw [norm_inv,← inv_inv R]
    exact inv_lt_inv₀ (inv_pos.mpr hR) (norm_pos_iff.mpr (hne z hz)) |>.mpr hh
  refine ⟨T⁻¹,by simp [he],hs,hT.inv hne,?_⟩
  have hq : R⁻¹ / ‖x⁻¹ - 0‖ = ‖x‖ / R := by rw [sub_zero,norm_inv]; field_simp
  have hl : 0 < 2 * Real.log (‖x‖/R) := mul_pos (by norm_num) (Real.log_pos ((one_lt_div hR).mpr hx))
  rw [(hd.inv (hne 0 (mem_ball_self zero_lt_one))).deriv,he,hq,sub_zero,norm_div,norm_neg,
    norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hl.le]
  field_simp

theorem exists_disk {x : ℂ} (hx : x ∉ P) :
    ∃ T : ℂ → ℂ, T 0 = x ∧ MapsTo T (ball 0 1) (P : Set ℂ)ᶜ ∧
      DifferentiableOn ℂ T (ball 0 1) ∧ ‖deriv T 0‖ = B.speed x := by
  let d := infDist x (P : Set ℂ)
  have hd : 0 < d := B.distance_pos hx
  have hS := B.speed_pos hx
  have he : B.speed x = d ∨ B.speed x = 2*d*Real.log (B.ε/d) ∨
      B.speed x = 2*‖x‖*Real.log (‖x‖/B.R) := by
    unfold speed
    rcases max_choice d (max (2*d*Real.log (B.ε/d)) (2*‖x‖*Real.log (‖x‖/B.R))) with h | h
    · exact Or.inl h
    exact Or.inr ((max_choice _ _).imp h.trans h.trans)
  rcases he with he | he | he
  · let T := fun z : ℂ => x + (d:ℂ) * z
    have ht (z) : HasDerivAt T (d:ℂ) z := by
      simpa [T] using ((hasDerivAt_id' z).const_mul (d:ℂ)).const_add x
    refine ⟨T,by simp [T],?_,fun z _ => (ht z).differentiableAt.differentiableWithinAt,?_⟩
    · intro z hz h
      have hh : d ≤ dist x (T z) := infDist_le_dist_of_mem h
      rw [dist_comm,dist_eq_norm,show T z - x = (d:ℂ)*z by simp [T],norm_mul,
        Complex.norm_real,Real.norm_of_nonneg hd.le] at hh
      exact (mul_lt_of_lt_one_right hd (mem_ball_zero_iff.mp hz)).not_ge hh
    · rw [(ht 0).deriv,Complex.norm_real,Real.norm_of_nonneg hd.le,he]
  · have hl : 0 < Real.log (B.ε/d) := pos_of_mul_pos_right (he ▸ hS) (by positivity)
    have hh : d < B.ε := (one_lt_div hd).mp ((Real.log_pos_iff (div_pos B.ε_pos hd).le).mp hl)
    obtain ⟨p,hp,eq⟩ := P.finite_toSet.isCompact.exists_infDist_eq_dist B.nonempty x
    change d = dist x p at eq
    obtain ⟨T,h₀,hm,ht,hu⟩ := Schottky.exists_punctured_disk (mem_ball.mpr (eq.symm.trans_lt hh))
      (dist_pos.mp (eq ▸ hd))
    refine ⟨T,h₀,fun z hz h => ?_,ht,?_⟩
    · have hne : T z ≠ p := (hm hz).2
      have hv := B.sep (T z) h p hp hne
      have hw := mem_ball.mp (hm hz).1
      linarith [B.ε_pos]
    · rw [hu.deriv,norm_mul,Complex.norm_real,← dist_eq_norm,← eq,Real.norm_of_nonneg (by positivity),he]
      ring
  · have hl : 0 < Real.log (‖x‖/B.R) := pos_of_mul_pos_right (he ▸ hS) (by positivity)
    have hh : B.R < ‖x‖ := (one_lt_div B.R_pos).mp
      ((Real.log_pos_iff (div_nonneg (norm_nonneg x) B.R_pos.le)).mp hl)
    obtain ⟨T,h₀,hm,ht,hu⟩ := exterior_disk B.R_pos hh
    exact ⟨T,h₀,fun z hz h => by linarith [hm z hz,B.bound _ h,B.R_pos],ht,hu.trans he.symm⟩

end ZilberPink.Energy.Cutoff.CuspScale
