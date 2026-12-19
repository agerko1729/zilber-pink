import ZilberPink.MotionCuspDisk
import ZilberPink.MotionCuspGaps

/-!
# Disks from logarithmic gaps

The exponential of a linear disk stays strictly within
the gap in logarithmic radii around the chosen puncture.
-/

namespace ZilberPink.Energy.Cutoff.CuspScale

open Set Metric

variable {P : Finset ℂ} (B : CuspScale P)

theorem exists_annulus_disk {p x : ℂ} (hp : p ∈ P) (hx : x ∉ P) (hs : 0 < B.annulusSpeed p x) :
    ∃ T : ℂ → ℂ, T 0 = x ∧ MapsTo T (ball 0 1) (P : Set ℂ)ᶜ ∧
      DifferentiableOn ℂ T (ball 0 1) ∧ ‖deriv T 0‖ = B.annulusSpeed p x := by
  have hr : 0 < dist x p := dist_pos.mpr (fun h => hx (h.symm ▸ hp))
  let L := B.annulusSpeed p x / dist x p
  have hl : 0 < L := div_pos hs hr
  have he : dist x p * L = B.annulusSpeed p x := mul_div_cancel₀ _ hr.ne'
  let T := fun z : ℂ => p + (x-p) * Complex.exp ((L:ℂ)*z)
  have hd (z) : HasDerivAt T ((x-p) * (Complex.exp ((L:ℂ)*z) * (L:ℂ))) z := by
    simpa [T] using ((((hasDerivAt_id' z).const_mul (L:ℂ)).cexp).const_mul (x-p)).const_add p
  refine ⟨T,by simp [T],?_,fun z _ => (hd z).differentiableAt.differentiableWithinAt,?_⟩
  · intro z hz h
    have ht : dist (T z) p = dist x p * Real.exp (L*z.re) := by
      simp [T,dist_eq_norm,Complex.norm_exp,Complex.mul_re]
    have hlog : |Real.log (dist x p) - Real.log (dist (T z) p)| = L * |z.re| := by
      rw [ht,Real.log_mul hr.ne' (Real.exp_ne_zero _),Real.log_exp,
        show Real.log (dist x p) - (Real.log (dist x p) + L*z.re) = -(L*z.re) by ring,
        abs_neg,abs_mul,abs_of_pos hl]
    have hb := B.annulusSpeed_le h p x
    rw [annulusGap,hlog,← mul_assoc,he] at hb
    exact (mul_lt_of_lt_one_right hs ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))).not_ge hb
  · rw [(hd 0).deriv,mul_zero,Complex.exp_zero,one_mul,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hl.le,← dist_eq_norm,he]

theorem exists_uniform_disk {x : ℂ} (hx : x ∉ P) :
    ∃ T : ℂ → ℂ, T 0 = x ∧ MapsTo T (ball 0 1) (P : Set ℂ)ᶜ ∧
      DifferentiableOn ℂ T (ball 0 1) ∧ ‖deriv T 0‖ = B.uniformSpeed x := by
  rcases max_choice (B.speed x) (P.sup' B.nonempty (fun p => B.annulusSpeed p x)) with h | h
  · rw [uniformSpeed,h]
    exact B.exists_disk hx
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup' B.nonempty (fun p => B.annulusSpeed p x)
  have he' : B.uniformSpeed x = B.annulusSpeed p x := h.trans he
  rw [he']
  exact B.exists_annulus_disk hp hx (he' ▸ B.uniformSpeed_pos hx)

end ZilberPink.Energy.Cutoff.CuspScale
